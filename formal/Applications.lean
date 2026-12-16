import Arity
open Finset
namespace Equality

-- Use the largest whole number of blocks that fits at this degree.
theorem full_exponent (n D : ℕ) (pos : 1 ≤ D) (room : 4*D+1 ≤ n) :
    ∃ L : ℕ, ∃ Y : Fin (L+1) → Finset ℕ, ∃ X : Finset ℕ,
      L + 1 = (n - 1)/(2*D) - 1 ∧ arity Y X = n ∧
      ∀ d : ℕ, 1 ≤ d → d ≤ D →
      IsLeast {W : ℕ | attainable Y X d W} (2^((n - 1)/(2*D) - 1)) := by
  have hi : 2 ≤ (n-1) / (2*D) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    omega
  apply every_size (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ (n-1)/(2*D))]
  have hh := Nat.mul_div_le (n-1) (2*D)
  omega

-- Every one of the tests in this family accepts a singleton in the
-- zeroth block, and rejects the empty assignment.
theorem nonconstant {L : ℕ} (Y : Fin (L+1) → Finset ℕ) (X : Finset ℕ)
    (pos : 0 < (Y 0).card) :
    (∃ U : Fin (L+1) → Finset ℕ, (∀ i, U i ⊆ Y i) ∧
      ∃ V ⊆ X, onSlice U V) ∧
    (∃ U : Fin (L+1) → Finset ℕ, (∀ i, U i ⊆ Y i) ∧
      ∃ V ⊆ X, ¬onSlice U V) := by
  obtain ⟨x,hx⟩ := card_pos.mp pos
  let U : Fin (L+1) → Finset ℕ := fun i => if i = 0 then {x} else ∅
  refine ⟨⟨U,?_,∅,empty_subset _,?_⟩,
             ⟨fun _ => ∅,fun _ => empty_subset _,∅,empty_subset _,?_⟩⟩
  · intro i
    by_cases h : i = 0
    · subst i; simp [U,hx]
    · simp [U,h]
  · unfold onSlice
    rw [sum_eq_single (0 : Fin (L+1))]
    · simp [U]
    · intro i _ hi
      simp [U,hi]
    · simp
  · simp [onSlice]

theorem example_large :
    ∃ Y : Fin 100 → Finset ℕ, ∃ X : Finset ℕ,
      arity Y X = 202001 ∧
      ∀ d : ℕ, 1 ≤ d → d ≤ 1000 →
        IsLeast {W : ℕ | attainable Y X d W} 1267650600228229401496703205376 := by
  obtain ⟨L,Y,X,hL,hs,hw⟩ := every_size (t:=100) (D:=1000)
    (n:=202001) (by decide) (by decide)
  have he : L = 99 := by omega
  subst L
  exact ⟨Y,X,hs,hw⟩

#print axioms Equality.full_exponent
#print axioms Equality.nonconstant
#print axioms Equality.example_large
end Equality
