import Main
import Mathlib.Algebra.BigOperators.Fin
open Finset
namespace Equality
variable {L : ℕ}

def counts (i : Fin (L+1)) (u : Fin (L+1) → ℚ) : ℚ :=
  (if _h : i.val = 0 then 1 else u ⟨i.val - 1,by omega⟩) + 2 * u i

def sizes (i : Fin (L+1)) (u : Fin (L+1) → ℕ) : ℕ :=
  (if _h : i.val = 0 then 1 else u ⟨i.val - 1,by omega⟩) + 2 * u i

theorem counts_aff (i : Fin (L+1)) : Aff (counts i) := by
  unfold counts
  by_cases h : i.val = 0
  · simp only [dite_eq_left h]
    exact (aff_const 1).add ((aff_var i).scale 2)
  · simp only [dite_eq_right h]
    exact (aff_var _).add ((aff_var i).scale 2)

theorem counts_nat (u : Fin (L+1) → ℕ) (i : Fin (L+1)) :
    counts i (fun j => (u j : ℚ)) = (sizes i u : ℚ) := by
  by_cases h : i.val = 0 <;> simp [counts,sizes,h]

theorem sizes_le {u : Fin (L+1) → ℕ} {D : ℕ} (hu : (∑ i, u i) ≤ D)
    (i : Fin (L+1)) : sizes i u ≤ 2 * D + if i.val = 0 then 1 else 0 := by
  unfold sizes
  by_cases h : i.val = 0
  · have hle : u i ≤ D := (single_le_sum (fun j _ => Nat.zero_le (u j)) (mem_univ i)).trans hu
    simp only [dite_eq_left h,ite_eq_left h]
    omega
  · let j : Fin (L+1) := ⟨i.val - 1, by omega⟩
    have hj : j ≠ i := by
      intro he
      have he' := congrArg Fin.val he
      dsimp [j] at he'
      omega
    have hle : u j ≤ ∑ t ∈ univ.erase i, u t :=
      single_le_sum (fun t _ => Nat.zero_le (u t)) (mem_erase.mpr ⟨hj,mem_univ j⟩)
    have hh := sum_erase_add univ u (mem_univ i)
    simp only [dite_eq_right h,ite_eq_right h]
    change u j + 2 * u i ≤ 2*D + 0
    omega

theorem telescope (u : Fin (L+1) → ℚ) :
    (∑ i : Fin (L+1), (-2 : ℚ)^i.val * counts i u) +
      (-2 : ℚ)^(L+1) * u (Fin.last L) = 1 := by
  let a := fun i : Fin (L+1) => (-2 : ℚ)^i.val *
    (if _h : i.val = 0 then 1 else u ⟨i.val - 1,by omega⟩)
  let b := fun i : Fin (L+1) => (-2 : ℚ)^i.val * (2 * u i)
  have ha : a 0 = 1 := by simp [a]
  have hab : ∀ i : Fin L, a i.succ = -b i.castSucc := by
    intro i
    have he : (⟨i.succ.val-1, by omega⟩ : Fin (L+1)) = i.castSucc := by ext; simp
    simp only [a,b,dite_eq_right (show i.succ.val ≠ 0 by simp),he]
    simp only [Fin.val_succ,Fin.val_castSucc,pow_succ]
    ring
  simp only [counts,mul_add,sum_add_distrib]
  change (∑ i, a i) + (∑ i, b i) + _ = _
  rw [Fin.sum_univ_succ a, Fin.sum_univ_castSucc b,ha]
  simp only [hab,sum_neg_distrib]
  have he : b (Fin.last L) = - ((-2 : ℚ)^(L+1) * u (Fin.last L)) := by
    simp only [b,Fin.val_last,pow_succ]
    ring
  rw [he]
  ring

def rootVector (i : Fin (L+1)) : ℚ := 1 / (-2 : ℚ)^(i.val+1)

theorem root_zero (i : Fin (L+1)) : counts i rootVector = 0 := by
  by_cases h : i.val = 0
  · norm_num [counts,rootVector,h]
  · simp only [counts,dite_eq_right h,rootVector,show i.val-1+1 = i.val by omega,pow_succ]
    field_simp
    ring

variable {α β : Type} [DecidableEq α] [DecidableEq β]
def onSlice (U : Fin (L+1) → Finset α) (V : Finset β) : Prop :=
  (∑ i : Fin (L+1), (-2 : ℚ)^i.val * (U i).card) +
      (-2 : ℚ)^(L+1) * V.card = 1

theorem chain_lower {P : Finset (Term (Fin (L+1)) α β)}
    {c : Term (Fin (L+1)) α β → ℤ}
    {Y : Fin (L+1) → Finset α} {X : Finset β} {D : ℕ}
    (inY : ∀ w ∈ P, ∀ i, w.1 i ⊆ Y i) (inX : ∀ w ∈ P, w.2 ⊆ X)
    (hd : ∀ w ∈ P, cost w ≤ D)
    (h0 : top P c ∅ ≠ 0)
    (big : ∀ i, 2 * D + (if i.val = 0 then 1 else 0) ≤ (Y i).card)
    (size : 2*D ≤ X.card)
    (van : ∀ U : Fin (L+1) → Finset α, (∀ i, U i ⊆ Y i) →
        ∀ V ⊆ X, onSlice U V → polynomial P c U V = 0) :
    ∃ S ⊆ X, S ≠ ∅ ∧ (fun _ => ∅, S) ∈ P ∧ c (fun _ => ∅, S) ≠ 0 ∧
      (-2 : ℤ)^(L+1) ∣ c (fun _ => ∅, S) ∧
      2^(L+1) ≤ (c (fun _ => ∅, S)).natAbs := by
  have hr : (-2 : ℤ)^(L+1) ≠ 0 := pow_ne_zero _ (by decide)
  have hp : IsCoprime ((-2 : ℤ)^(L+1)) 1 := ⟨0,1,by simp⟩
  have result := affine_lower inY inX hd h0 size hr hp counts
    (fun v => v (Fin.last L)) counts_aff (aff_var _) (by
      intro u hu
      refine ⟨fun i => sizes i u, u (Fin.last L),
        fun i => (sizes_le hu i).trans (big i),?_,counts_nat u,rfl,?_⟩
      · exact (single_le_sum (fun i _ => Nat.zero_le (u i)) (mem_univ _)).trans hu
      · intro U hU V hv vc
        apply van U (fun i => (hU i).1) V hv
        unfold onSlice
        simp only [fun i => (hU i).2,vc,← counts_nat]
        exact telescope (fun j => (u j : ℚ))) rootVector
    root_zero (by simp [rootVector])
  simpa only [Int.natAbs_pow,show (-2 : ℤ).natAbs = 2 by decide] using result

#print axioms Equality.chain_lower
end Equality
