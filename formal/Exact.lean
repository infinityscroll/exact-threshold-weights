import Linear
open Finset
namespace Equality
variable {L : ℕ} {α β : Type} [DecidableEq α] [DecidableEq β]

-- All integer multilinear polynomials of degree at most d in the indicated
-- blocks, measured by a bound on every nonconstant coefficient.
def attainable (Y : Fin (L+1) → Finset α) (X : Finset β) (d W : ℕ) : Prop :=
  ∃ P : Finset (Term (Fin (L+1)) α β), ∃ c : Term (Fin (L+1)) α β → ℤ,
    (∀ w ∈ P, ∀ i, w.1 i ⊆ Y i) ∧ (∀ w ∈ P, w.2 ⊆ X) ∧
    (∀ w ∈ P, cost w ≤ d) ∧
    (∀ w ∈ P, w ≠ baseTerm → (c w).natAbs ≤ W) ∧
    (∀ U : Fin (L+1) → Finset α, (∀ i, U i ⊆ Y i) →
      ∀ V ⊆ X, polynomial P c U V = 0 ↔ onSlice U V)

theorem upper (Y : Fin (L+1) → Finset α) (X : Finset β) {d : ℕ} (hd : 1 ≤ d) :
    attainable Y X d (2^(L+1)) := by
  let a := fun i : Fin (L+1) => (-2 : ℤ)^i.val
  let b := (-2 : ℤ)^(L+1)
  refine ⟨linear Y X,weights a b,?_,?_,?_,?_,?_⟩
  · intro w hw j
    rcases linear_cases hw with h|⟨i,x,hx,h⟩|⟨x,_,h⟩
    · subst w; exact empty_subset _
    · subst w
      by_cases hj : j = i
      · subst j; simp [early,hx]
      · simp [early,hj]
    · subst w; exact empty_subset _
  · intro w hw
    rcases linear_cases hw with h|⟨i,x,_,h⟩|⟨x,hx,h⟩
    · subst w; exact empty_subset _
    · subst w; exact empty_subset _
    · subst w; simpa [late] using hx
  · intro w hw
    rcases linear_cases hw with h|⟨i,x,_,h⟩|⟨x,_,h⟩
    · subst w; simp [cost,baseTerm]
    · subst w
      unfold cost
      rw [sum_eq_single i]
      · simpa [early] using hd
      · intro j _ hj; simp [early,hj]
      · simp
    · subst w; simpa [cost,late] using hd
  · intro w hw hn
    rcases linear_cases hw with h|⟨i,x,_,h⟩|⟨x,_,h⟩
    · exact (hn h).elim
    · subst w
      rw [early_wt]
      simp only [a,Int.natAbs_pow,show (-2 : ℤ).natAbs = 2 by decide]
      exact Nat.pow_le_pow_right (by decide) (Nat.le_of_lt i.isLt)
    · subst w
      simp [weights,late,b,Int.natAbs_pow]
  · intro U hu V hv
    rw [eval_linear hu hv]
    unfold onSlice
    simp only [a,b,Int.cast_pow,Int.cast_neg,Int.cast_ofNat]
    constructor <;> intro he <;> linarith

theorem exact_weight {Y : Fin (L+1) → Finset α} {X : Finset β} {D d : ℕ}
    (big : ∀ i, 2 * D + (if i.val = 0 then 1 else 0) ≤ (Y i).card)
    (size : 2*D ≤ X.card) (pos : 1 ≤ d) (le : d ≤ D) :
    IsLeast {W : ℕ | attainable Y X d W} (2^(L+1)) := by
  refine ⟨upper Y X pos,?_⟩
  intro W hW
  obtain ⟨P,c,inY,inX,hd,bound,rep⟩ := hW
  have h0 : top P c ∅ ≠ 0 := by
    intro he
    have bad := (rep (fun _ => ∅) (fun _ => empty_subset _) ∅ (empty_subset _)).mp
      (by rw [origin,he,Int.cast_zero])
    simp [onSlice] at bad
  obtain ⟨S,_,hn,hm,_,_,hl⟩ := chain_lower inY inX
    (fun w hw => (hd w hw).trans le) h0 big size
    (fun U hu V hv => (rep U hu V hv).mpr)
  exact hl.trans (bound _ hm (fun he => hn (congrArg Prod.snd he)))

#print axioms Equality.exact_weight
end Equality
