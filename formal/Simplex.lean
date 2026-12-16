import Average
open Finset
namespace Equality

variable {ι : Type} [Fintype ι]

def mono (a : ι → ℕ) (v : ι → ℚ) : ℚ :=
  ∏ i, fall (v i) (a i)

def evaluate (B : Finset (ι → ℕ)) (c : (ι → ℕ) → ℚ) (v : ι → ℚ) : ℚ :=
  ∑ a ∈ B, c a * mono a v

theorem no_overlap {a b : ι → ℕ} (h : ¬ a ≤ b) :
    mono a (fun i => (b i : ℚ)) = 0 := by
  have ex : ∃ i, b i < a i := by
    by_contra! hn
    exact h hn
  obtain ⟨i,hi⟩ := ex
  apply prod_eq_zero (mem_univ i)
  rw [fall_nat, Nat.descFactorial_eq_zero_iff_lt.mpr hi, Nat.cast_zero]

theorem mono_diag (a : ι → ℕ) :
    mono a (fun i => (a i : ℚ)) ≠ 0 :=
  prod_ne_zero_iff.mpr fun i _ => fall_ne_zero (le_refl (a i))

theorem triangular {B : Finset (ι → ℕ)} {c : (ι → ℕ) → ℚ}
    (hz : ∀ b ∈ B, evaluate B c (fun i => (b i : ℚ)) = 0) :
    ∀ b ∈ B, c b = 0 := by
  by_contra! h
  let S := B.filter (fun a => c a ≠ 0)
  have hne : S.Nonempty := by
    obtain ⟨b,hb,hc⟩ := h
    exact ⟨b,mem_filter.mpr ⟨hb,hc⟩⟩
  obtain ⟨b,hb,least⟩ := exists_min_image S (fun a => ∑ i, a i) hne
  obtain ⟨bmem,bne⟩ := mem_filter.mp hb
  have eq := hz b bmem
  unfold evaluate at eq
  rw [sum_eq_single_of_mem b bmem] at eq
  · exact (mul_ne_zero bne (mono_diag b)) eq
  · intro a ha hab
    by_cases hc : c a = 0
    · rw [hc,zero_mul]
    have notle : ¬ a ≤ b := by
      intro hle
      have hv : ∃ i ∈ (univ : Finset ι), a i < b i := by
        by_contra! no
        exact hab (le_antisymm hle (fun i => no i (mem_univ i)))
      exact (not_lt_of_ge (least _ (mem_filter.mpr ⟨ha,hc⟩)))
        (sum_lt_sum (fun i _ => hle i) hv)
    rw [no_overlap notle,mul_zero]

theorem simplex {B : Finset (ι → ℕ)} {c : (ι → ℕ) → ℚ} {D : ℕ}
    (degree : ∀ a ∈ B, ∑ i, a i ≤ D)
    (hz : ∀ u : ι → ℕ, (∑ i, u i) ≤ D → evaluate B c (fun i => (u i : ℚ)) = 0)
    (v : ι → ℚ) : evaluate B c v = 0 := by
  have h := triangular (B:=B) (c:=c) (fun b hb => hz b (degree b hb))
  exact sum_eq_zero (fun a ha => by rw [h a ha,zero_mul])

#print axioms Equality.simplex
end Equality
