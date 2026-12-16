import Exact
import Mathlib.Data.Nat.Sqrt
open Finset
namespace Equality

-- Each pair (i,x) specifies a separate variable. The final block has
-- its own tag, so reusing a number in two blocks causes no identification.
def arity {L : ℕ} (Y : Fin (L+1) → Finset ℕ) (X : Finset ℕ) : ℕ :=
  (∑ i, (Y i).card) + X.card

def firstBlocks (D L : ℕ) (i : Fin (L+1)) : Finset ℕ :=
   range (2*D + if i.val = 0 then 1 else 0)

theorem every_size {D n t : ℕ} (pt : 1 ≤ t) (fit : 2*D*(t+1)+1 ≤ n) :
    ∃ L : ℕ, ∃ Y : Fin (L+1) → Finset ℕ, ∃ X : Finset ℕ,
      L + 1 = t ∧ arity Y X = n ∧
      ∀ d : ℕ, 1 ≤ d → d ≤ D → IsLeast {W : ℕ | attainable Y X d W} (2^t) := by
  cases t with
  | zero => omega
  | succ L =>
    let Y := firstBlocks D L
    let X := range (n - (2 * D * (L+1) + 1))
    have big : ∀ i, 2 * D + (if i.val = 0 then 1 else 0) ≤ (Y i).card := by
      intro i; simp [Y,firstBlocks]
    have hsum : (∑ i, (Y i).card) = 2*D*(L+1)+1 := by
      simp only [Y,firstBlocks,card_range,sum_add_distrib, sum_const,card_univ,
        Fintype.card_fin,smul_eq_mul,Fin.val_eq_zero_iff]
      simp [mul_comm]
    have hfit : 2 * D * (L+1) + 1 + 2 * D ≤ n := by
      convert fit using 1
      ring
    have hx : 2 * D ≤ X.card := by simp only [X,card_range]; omega
    refine ⟨L,Y,X,rfl,?_,fun d hd le => exact_weight big hx hd le⟩
    unfold arity
    rw [hsum]
    simp only [X,card_range]
    omega

theorem sqrt_tradeoff (n : ℕ) (hn : 64 ≤ n) :
    ∃ L : ℕ, ∃ Y : Fin (L+1) → Finset ℕ, ∃ X : Finset ℕ,
      L + 1 = n.sqrt / 2 - 2 ∧ arity Y X = n ∧
      ∀ d : ℕ, 1 ≤ d → d ≤ n.sqrt →
        IsLeast {W : ℕ | attainable Y X d W} (2^(n.sqrt / 2 - 2)) := by
  have hs : 8 ≤ n.sqrt := Nat.le_sqrt.mpr hn
  apply every_size (by omega)
  have he : 2 * (n.sqrt / 2 - 2 + 1) + 1 ≤ n.sqrt := by omega
  have hm := Nat.mul_le_mul_left n.sqrt he
  have sq : n.sqrt * n.sqrt ≤ n := Nat.sqrt_le n
  nlinarith

#print axioms Equality.every_size
#print axioms Equality.sqrt_tradeoff
end Equality
