import Blocks
open Finset
namespace Equality
variable {ι κ α β : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [DecidableEq α] [DecidableEq β]

-- The blocks indexed by κ come first. The last block uses a separate
-- alphabet β. A support consists of its selected subsets in every block.
abbrev Term (κ α β : Type) := (κ → Finset α) × Finset β

def cost (w : Term κ α β) : ℕ := w.2.card + ∑ i, (w.1 i).card

def value (w : Term κ α β) (U : κ → Finset α) (V : Finset β) : ℚ :=
  (∏ i, bit (w.1 i) (U i)) * bit w.2 V

def averageTerm (w : Term κ α β) (Y : κ → Finset α) (T : Finset β)
    (s : κ → ℚ) (z : ℚ) : ℚ :=
  (∏ i, fall (s i) (w.1 i).card / fall (Y i).card (w.1 i).card) *
    (fall z w.2.card / fall T.card w.2.card)

omit [DecidableEq κ] [DecidableEq α] [DecidableEq β] in
theorem avg_span (w : Term κ α β) (Y : κ → Finset α) (T : Finset β)
    (s : κ → (ι → ℚ) → ℚ) (z : (ι → ℚ) → ℚ)
    (hs : ∀ i, Aff (s i)) (hz : Aff z) :
    Span (cost w) (fun u => averageTerm w Y T (fun i => s i u) (z u)) := by
  have h := hz.falling (d:=0) (span_const 1) w.2.card (fall T.card w.2.card)
  simp only [zero_add,mul_one] at h
  exact aff_product univ s (fun i => (Y i).card) (fun i => (w.1 i).card) hs h

def polynomial (P : Finset (Term κ α β)) (c : Term κ α β → ℤ)
    (U : κ → Finset α) (V : Finset β) : ℚ := ∑ w ∈ P, c w * value w U V

def Q (P : Finset (Term κ α β)) (c : Term κ α β → ℤ)
    (Y : κ → Finset α) (T : Finset β) (s : κ → ℚ) (z : ℚ) : ℚ :=
  ∑ w ∈ P, c w * averageTerm w Y T s z

theorem Q_grid {P : Finset (Term κ α β)} {c : Term κ α β → ℤ}
    {Y : κ → Finset α} {T : Finset β} {k : κ → ℕ} {l : ℕ}
    (inY : ∀ w ∈ P, ∀ i, w.1 i ⊆ Y i) (inT : ∀ w ∈ P, w.2 ⊆ T)
    (hk : ∀ i, k i ≤ (Y i).card) (hl : l ≤ T.card)
    (van : ∀ U : κ → Finset α, (∀ i, U i ⊆ Y i ∧ (U i).card = k i) →
         ∀ V ⊆ T, V.card = l → polynomial P c U V = 0) :
    Q P c Y T (fun i => (k i : ℚ)) l = 0 := by
  let B := Fintype.piFinset (fun i => (Y i).powersetCard (k i))
  let C := T.powersetCard l
  let p := ∏ i, ((Y i).card.choose (k i) : ℚ)
  let q : ℚ := T.card.choose l
  have he : (∑ U ∈ B, ∑ V ∈ C, polynomial P c U V) = 0 := by
    apply sum_eq_zero
    intro U hu
    apply sum_eq_zero
    intro V hv
    exact van U (fun i => mem_powersetCard.mp (Fintype.mem_piFinset.mp hu i))
      V (mem_powersetCard.mp hv).1 (mem_powersetCard.mp hv).2
  have eq : Q P c Y T (fun i => (k i : ℚ)) l =
       (∑ U ∈ B, ∑ V ∈ C, polynomial P c U V) / (p*q) := by
    unfold polynomial Q
    conv_rhs =>
      lhs
      arg 2
      ext
      rw [sum_comm]
    rw [sum_comm, sum_div]
    refine sum_congr rfl ?_
    intro w hw
    have ho : (∑ U ∈ B, ∏ i, bit (w.1 i) (U i)) / p =
        ∏ i, fall (k i) (w.1 i).card / fall (Y i).card (w.1 i).card :=
      on_blocks w.1 Y k hk (inY w hw)
    have ht : (∑ V ∈ C, bit w.2 V) / q = fall l w.2.card / fall T.card w.2.card :=
      one_monomial (inT w hw) hl
    unfold averageTerm value
    rw [← ho, ← ht]
    simp only [← mul_sum,← sum_mul]
    ring
  rw [eq,he,zero_div]


theorem interpolated {P : Finset (Term κ α β)} {c : Term κ α β → ℤ}
    {Y : κ → Finset α} {T : Finset β} {D : ℕ}
    (inY : ∀ w ∈ P, ∀ i, w.1 i ⊆ Y i) (inT : ∀ w ∈ P, w.2 ⊆ T)
    (hd : ∀ w ∈ P, cost w ≤ D)
    (s : κ → (ι → ℚ) → ℚ) (z : (ι → ℚ) → ℚ)
    (hs : ∀ i, Aff (s i)) (hz : Aff z)
    (cover : ∀ u : ι → ℕ, (∑ i, u i) ≤ D →
       ∃ k : κ → ℕ, ∃ l : ℕ,
          (∀ i, k i ≤ (Y i).card) ∧ l ≤ T.card ∧
          (∀ i, s i (fun j => (u j : ℚ)) = k i) ∧ z (fun j => (u j : ℚ)) = l ∧
          (∀ U : κ → Finset α, (∀ i, U i ⊆ Y i ∧ (U i).card = k i) →
            ∀ V ⊆ T, V.card = l → polynomial P c U V = 0))
    (v : ι → ℚ) : Q P c Y T (fun i => s i v) (z v) = 0 := by
  have sp : Span D (fun u => Q P c Y T (fun i => s i u) (z u)) :=
    span_sum P (fun w u => c w * averageTerm w Y T (fun i => s i u) (z u))
      (fun w hw => (((avg_span w Y T s z hs hz).up (hd w hw)).scale (c w)))
  apply sp.vanish _ v
  intro u hu
  obtain ⟨k,l,hk,hl,sk,zl,hvan⟩ := cover u hu
  have se : (fun i => s i (fun j => (u j : ℚ))) = fun i => (k i : ℚ) := funext sk
  simpa only [zl,se] using (Q_grid inY inT hk hl hvan)

#print axioms Equality.interpolated
end Equality
