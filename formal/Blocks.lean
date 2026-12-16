import Space
open Finset
namespace Equality

variable {ι : Type} [Fintype ι] [DecidableEq ι]
def Aff (g : (ι → ℚ) → ℚ) : Prop :=
  ∀ d (f : (ι → ℚ) → ℚ), Span d f → Span (d+1) (fun v => g v * f v)

theorem aff_const (x : ℚ) : Aff (ι:=ι) (fun _ => x) :=
  fun d _ h => (h.scale x).up (Nat.le_succ d)
theorem aff_var (i : ι) : Aff (fun v => v i) := fun _ _ h => h.times_var i
theorem Aff.add {f g : (ι → ℚ) → ℚ} (hf : Aff f) (hg : Aff g) :
    Aff (fun v => f v + g v) := by
  intro d h hh
  simp only [add_mul]
  exact (hf d h hh).add (hg d h hh)
theorem Aff.scale {f : (ι → ℚ) → ℚ} (hf : Aff f) (x : ℚ) :
    Aff (fun v => x*f v) := by
  intro d h hh
  simp only [mul_assoc]
  exact (hf d h hh).scale x

theorem Aff.falling {g : (ι → ℚ) → ℚ} (hg : Aff g)
    {f : (ι → ℚ) → ℚ} {d : ℕ} (hf : Span d f) (j : ℕ) (x : ℚ) :
    Span (d+j) (fun v => fall (g v) j / x * f v) := by
  induction j with
  | zero =>
    simp only [fall,range_zero,prod_empty,Nat.add_zero,one_div]
    exact hf.scale _
  | succ j ih =>
    have he : (fun v => fall (g v) (j+1) / x * f v) =
        (fun v => (g v + -(j : ℚ)) * (fall (g v) j / x * f v)) := by
      funext v
      simp only [fall,prod_range_succ]
      ring
    rw [he]
    exact (hg.add (aff_const _)) _ _ ih

variable {κ : Type}

theorem aff_product (K : Finset κ) (g : κ → (ι → ℚ) → ℚ)
    (m j : κ → ℕ) (hg : ∀ i, Aff (g i)) {f : (ι → ℚ) → ℚ} {d : ℕ} (hf : Span d f) :
    Span (d+∑ i ∈ K, j i)
      (fun v => (∏ i ∈ K, fall (g i v) (j i) / fall (m i) (j i)) * f v) := by
  classical
  induction K using Finset.induction_on with
  | empty => simpa
  | @insert a K ha ih =>
    simp only [sum_insert ha,prod_insert ha,mul_assoc]
    rw [add_left_comm,add_comm (j a)]
    exact (hg a).falling ih (j a) _

variable [Fintype κ] [DecidableEq κ]
variable {α : Type} [DecidableEq α]

def bit (S U : Finset α) : ℚ := if S ⊆ U then 1 else 0

theorem on_block {S T : Finset α} {k : ℕ} (hk : k ≤ T.card) :
    (∑ U ∈ T.powersetCard k, bit S U) / (T.card.choose k : ℚ) =
    if S ⊆ T then fall k S.card / fall T.card S.card else 0 := by
  by_cases h : S ⊆ T
  · rw [ite_eq_left h]; exact one_monomial h hk
  · rw [ite_eq_right h]
    have he : (∑ U ∈ T.powersetCard k, bit S U) = 0 := by
      refine sum_eq_zero ?_
      intro U hu
      exact ite_eq_right (fun hsu => h (hsu.trans (mem_powersetCard.mp hu).1))
    rw [he,zero_div]

theorem on_blocks (S T : κ → Finset α) (k : κ → ℕ) (hk : ∀ i, k i ≤ (T i).card)
    (hs : ∀ i, S i ⊆ T i) :
    (∑ U ∈ Fintype.piFinset (fun i => (T i).powersetCard (k i)),
        ∏ i, bit (S i) (U i)) / (∏ i, ((T i).card.choose (k i) : ℚ)) =
    ∏ i, fall (k i) (S i).card / fall (T i).card (S i).card := by
  rw [← prod_univ_sum _ (fun i U => bit (S i) U),← prod_div_distrib]
  refine prod_congr rfl ?_
  intro i _
  exact one_monomial (hs i) (hk i)

#print axioms Equality.aff_product
#print axioms Equality.on_blocks
end Equality
