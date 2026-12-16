import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.GCD
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
open Finset

namespace Equality
variable {α : Type} [DecidableEq α]

def level (a : Finset α → ℤ) (T : Finset α) (j : ℕ) : ℤ :=
  ∑ U ∈ powersetCard j T, a U

theorem step {a : Finset α → ℤ} {T : Finset α} {x : α} (h : x ∉ T) (j : ℕ) :
    level a (insert x T) (j+1) =
      level a T (j+1) + level (fun U => a (insert x U)) T j := by
  have dis : Disjoint (powersetCard (j+1) T) ((powersetCard j T).image (insert x)) := by
    rw [disjoint_left]
    intro U hU hg
    obtain ⟨V, _, rfl⟩ := mem_image.mp hg
    exact h ((mem_powersetCard.mp hU).1 (mem_insert_self _ _))
  have inj : Set.InjOn (insert x) (↑(powersetCard j T) : Set (Finset α)) := by
    intro U hU V hV huv
    have hu : x ∉ U := fun hx => h ((mem_powersetCard.mp hU).1 hx)
    have hv : x ∉ V := fun hx => h ((mem_powersetCard.mp hV).1 hx)
    simpa only [erase_insert hu, erase_insert hv] using
      congrArg (fun S : Finset α => S.erase x) huv
  unfold level
  rw [powersetCard_succ_insert h, sum_union dis, sum_image inj]

theorem isolate {R : ℤ} {m j : ℕ} {X : Finset α} {a : Finset α → ℤ}
    (size : m+j ≤ X.card)
    (h : ∀ T ⊆ X, m ≤ T.card → R ∣ level a T j)
    (S : Finset α) (hs : S ⊆ X) (hc : S.card = j) : R ∣ a S := by
  induction j generalizing X a S with
  | zero =>
    have se : S = ∅ := card_eq_zero.mp hc
    simpa [level,se] using h X (Subset.refl _) (by omega)
  | succ j ih =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    have hX := hs hx
    let a' : Finset α → ℤ := fun U => a (insert x U)
    have sub : m + j ≤ (X.erase x).card := by rw [card_erase_of_mem hX]; omega
    have h' : ∀ T ⊆ X.erase x, m ≤ T.card → R ∣ level a' T j := by
      intro T ht hm
      have hT : T ⊆ X := ht.trans (erase_subset _ _)
      have out : x ∉ T := fun hu => notMem_erase _ _ (ht hu)
      have hin : insert x T ⊆ X := insert_subset hX hT
      have added := h (insert x T) hin (by rw [card_insert_of_notMem out]; omega)
      rw [step out] at added
      exact (dvd_add_right (h T hT hm)).mp added
    have d := ih (a := a') sub h' (S.erase x) (erase_subset_erase x hs)
      (by rw [card_erase_of_mem hx]; omega)
    simpa [a', insert_erase hx] using d

def factor (p R : ℤ) (j : ℕ) : ℤ := ∏ i ∈ range j, (p - i * R)
def tail (m j J : ℕ) : ℤ := ∏ i ∈ range (J - j), ((m : ℤ) - j - i)

theorem factor_coprime {p R : ℤ} (hp : IsCoprime R p) (j : ℕ) :
    IsCoprime R (factor p R j) := by
  induction j with
  | zero => exact ⟨0,1,by simp [factor]⟩
  | succ j ih =>
    have ha : IsCoprime R (p - j * R) := by
      obtain ⟨u,v,h⟩ := hp
      exact ⟨u+v*j,v,by calc
        _ = u*R + v*p := by ring
        _ = 1 := h⟩
    unfold factor at *
    rw [prod_range_succ]
    exact ih.mul_right ha

def cleared (p R : ℤ) (m J : ℕ) (A : ℕ → ℤ) : ℤ :=
  ∑ j ∈ range (J+1), A j * factor p R j * tail m j J * R^(J-j)

theorem leading {p R : ℤ} {m J : ℕ} {A : ℕ → ℤ} (hp : IsCoprime R p)
    (h : cleared p R m J A = 0) : R ∣ A J := by
  unfold cleared at h
  rw [sum_range_succ] at h
  have small : R ∣ ∑ j ∈ range J, A j * factor p R j * tail m j J * R^(J-j) := by
    apply dvd_sum
    intro j hj
    have hlt := mem_range.mp hj
    exact dvd_mul_of_dvd_right (by simpa using pow_dvd_pow R (show 1 ≤ J-j by omega)) _
  have main := (dvd_add_right small).mp (show R ∣ _ from h ▸ dvd_zero R)
  apply (factor_coprime hp J).dvd_of_dvd_mul_right
  simpa [tail] using main

theorem coefficient_bound {p R : ℤ} {m J : ℕ} {X : Finset α} {a : Finset α → ℤ}
    (size : m+J ≤ X.card) (hp : IsCoprime R p)
    (roots : ∀ T ⊆ X, m ≤ T.card → cleared p R T.card J (level a T) = 0)
    (S : Finset α) (hs : S ⊆ X) (hc : S.card = J) (ne : a S ≠ 0) :
    R ∣ a S ∧ R.natAbs ≤ (a S).natAbs := by
  have h : R ∣ a S := isolate size (fun T ht hm => leading hp (roots T ht hm)) S hs hc
  exact ⟨h,Int.natAbs_le_of_dvd_ne_zero h ne⟩

#print axioms Equality.coefficient_bound
end Equality
