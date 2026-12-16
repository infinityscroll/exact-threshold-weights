import Axis
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open Finset
namespace Equality

variable {α : Type} [DecidableEq α]

theorem counting {T S : Finset α} {k : ℕ} (hs : S ⊆ T) (h : S.card ≤ k) :
    ((T.powersetCard k).filter (fun U => S ⊆ U)).card =
       (T.card - S.card).choose (k - S.card) := by
  rw [← card_sdiff_of_subset hs, ← card_powersetCard]
  refine card_bij (fun U _ => U \ S) ?_ ?_ ?_
  · intro U hu
    obtain ⟨ht,hU⟩ := mem_filter.mp hu
    obtain ⟨sub,card⟩ := mem_powersetCard.mp ht
    refine mem_powersetCard.mpr ⟨?_, by rw [card_sdiff_of_subset hU,card]⟩
    intro i hi
    exact mem_sdiff.mpr ⟨sub (mem_sdiff.mp hi).1, (mem_sdiff.mp hi).2⟩
  · intro U hu V hv he
    have h1 := (mem_filter.mp hu).2
    have h2 := (mem_filter.mp hv).2
    rw [← sdiff_union_of_subset h1, ← sdiff_union_of_subset h2,he]
  · intro V hv
    obtain ⟨vs,vc⟩ := mem_powersetCard.mp hv
    have vt : V ⊆ T := fun _ hi => (mem_sdiff.mp (vs hi)).1
    have hd : Disjoint V S := disjoint_left.mpr fun _ hi => (mem_sdiff.mp (vs hi)).2
    have card : (V ∪ S).card = k := by rw [card_union_of_disjoint hd, vc, Nat.sub_add_cancel h]
    have hi : V ∪ S ∈ T.powersetCard k :=
      mem_powersetCard.mpr ⟨union_subset vt hs,card⟩
    refine ⟨V ∪ S,mem_filter.mpr ⟨hi,subset_union_right⟩,?_⟩
    ext i
    simp only [mem_sdiff,mem_union]
    constructor
    · rintro ⟨h1|h1,h2⟩
      · exact h1
      · exact (h2 h1).elim
    · intro h1
      exact ⟨Or.inl h1,disjoint_left.mp hd h1⟩

theorem fall_nat (n j : ℕ) : fall n j = (n.descFactorial j : ℚ) := by
  induction j with
  | zero => simp [fall]
  | succ j ih =>
    by_cases h : j ≤ n
    · unfold fall at *
      rw [prod_range_succ,ih,Nat.descFactorial_succ]
      push_cast
      rw [Nat.cast_sub h, mul_comm]
    · have hlt : n < j := by omega
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero]
      apply prod_eq_zero (mem_range.mpr (show n < j.succ by omega))
      simp

theorem one_monomial {S T : Finset α} {k : ℕ} (hs : S ⊆ T) (hk : k ≤ T.card) :
    (∑ U ∈ T.powersetCard k, if S ⊆ U then (1:ℚ) else 0) /
    ((T.card.choose k : ℕ) : ℚ) = fall k S.card / fall T.card S.card := by
  have hc := card_le_card hs
  have den : (T.card.choose k : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  have fd := fall_ne_zero hc
  rw [sum_boole]
  by_cases h : S.card ≤ k
  · rw [counting hs h, div_eq_div_iff den fd,fall_nat,fall_nat,
        Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose]
    have z : (T.card.choose k : ℚ) * k.choose S.card =
        (T.card.choose S.card : ℚ) * (T.card-S.card).choose (k-S.card) := by
      exact_mod_cast (Nat.choose_mul (n:=T.card) h)
    push_cast
    calc
      _ = (S.card.factorial : ℚ) * (T.card.choose S.card *
          ((T.card-S.card).choose (k-S.card) : ℚ)) := by ring
      _ = _ := by rw [← z]; ring
  · have hemp : (T.powersetCard k).filter (fun U => S ⊆ U) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro U hu
      obtain ⟨a,b⟩ := mem_filter.mp hu
      have he := (mem_powersetCard.mp a).2
      have := card_le_card b
      omega
    rw [hemp,card_empty, fall_nat, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
    simp

#print axioms Equality.one_monomial
end Equality
