import Coefficient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Algebra.BigOperators.Field
open Finset
namespace Equality

def fall (x : ℚ) (j : ℕ) : ℚ := ∏ i ∈ range j, (x - i)

def axis (A : ℕ → ℤ) (m J : ℕ) (t : ℚ) : ℚ :=
  ∑ j ∈ range (J+1), (A j : ℚ) * fall t j / fall m j

theorem fall_ne_zero {j m : ℕ} (h : j ≤ m) : fall m j ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i hi
  apply sub_ne_zero.mpr
  exact_mod_cast (show m ≠ i by have := mem_range.mp hi; omega)

theorem fall_scaled {p R : ℤ} (h : R ≠ 0) (j : ℕ) :
    fall ((p : ℚ)/R) j * (R : ℚ)^j = factor p R j := by
  have hr : (R : ℚ) ≠ 0 := by exact_mod_cast h
  unfold fall factor
  push_cast
  conv_lhs =>
    rhs
    rw [← card_range j, ← prod_const]
  rw [← prod_mul_distrib]
  refine prod_congr rfl ?_
  intro i _
  field_simp

theorem fall_split {J j : ℕ} (m : ℕ) (hj : j ≤ J) :
    fall m J = fall m j * tail m j J := by
  unfold fall tail
  push_cast
  have h := prod_range_add (fun i : ℕ => (m : ℚ) - i) j (J-j)
  rw [Nat.add_sub_of_le hj] at h
  rw [h]
  congr 1
  refine prod_congr rfl ?_
  intro i _
  push_cast
  ring

theorem clear_axis {p R : ℤ} {m J : ℕ} {A : ℕ → ℤ}
    (hr : R ≠ 0) (size : J ≤ m) (h : axis A m J ((p : ℚ)/R) = 0) :
    cleared p R m J A = 0 := by
  have hq : (R : ℚ) ≠ 0 := by exact_mod_cast hr
  have ht : axis A m J ((p : ℚ)/R) * (fall m J * (R : ℚ)^J) = (cleared p R m J A : ℚ) := by
    unfold cleared axis
    push_cast
    rw [sum_mul]
    refine sum_congr rfl ?_
    intro j hj
    have hj' : j ≤ J := Nat.le_of_lt_succ (mem_range.mp hj)
    have hf := fall_ne_zero (hj'.trans size)
    rw [fall_split m hj', ← fall_scaled (p:=p) hr, pow_sub₀ _ hq hj']
    field_simp
  rw [h, zero_mul] at ht
  exact_mod_cast ht.symm

theorem from_axis {α : Type} [DecidableEq α] {p R : ℤ} {m J : ℕ}
    {X : Finset α} {a : Finset α → ℤ}
    (size : m+J ≤ X.card) (hJ : J ≤ m) (hr : R ≠ 0) (hp : IsCoprime R p)
    (roots : ∀ T ⊆ X, m ≤ T.card → axis (level a T) T.card J ((p : ℚ)/R) = 0)
    (S : Finset α) (hs : S ⊆ X) (hc : S.card = J) (ne : a S ≠ 0) :
    R ∣ a S ∧ R.natAbs ≤ (a S).natAbs :=
  coefficient_bound size hp
      (fun T ht hm => clear_axis hr (hJ.trans hm) (roots T ht hm)) S hs hc ne

#print axioms Equality.from_axis
end Equality
