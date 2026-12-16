import Reduce
open Finset
namespace Equality
variable {ι κ α β : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [DecidableEq α] [DecidableEq β]

theorem affine_lower {P : Finset (Term κ α β)} {c : Term κ α β → ℤ}
    {Y : κ → Finset α} {X : Finset β} {D : ℕ}
    (inY : ∀ w ∈ P, ∀ i, w.1 i ⊆ Y i) (inX : ∀ w ∈ P, w.2 ⊆ X)
    (hd : ∀ w ∈ P, cost w ≤ D)
    (h0 : top P c ∅ ≠ 0) (size : 2*D ≤ X.card)
    {p R : ℤ} (hr : R ≠ 0) (hp : IsCoprime R p)
    (s : κ → (ι → ℚ) → ℚ) (z : (ι → ℚ) → ℚ)
    (hs : ∀ i, Aff (s i)) (hz : Aff z)
    (cover : ∀ u : ι → ℕ, (∑ i, u i) ≤ D →
       ∃ k : κ → ℕ, ∃ l : ℕ,
          (∀ i, k i ≤ (Y i).card) ∧ l ≤ D ∧
          (∀ i, s i (fun j => (u j : ℚ)) = k i) ∧ z (fun j => (u j : ℚ)) = l ∧
          (∀ U : κ → Finset α, (∀ i, U i ⊆ Y i ∧ (U i).card = k i) →
            ∀ V ⊆ X, V.card = l → polynomial P c U V = 0))
    (v : ι → ℚ) (vs : ∀ i, s i v = 0) (vz : z v = (p : ℚ) / R) :
    ∃ S ⊆ X, S ≠ ∅ ∧ (fun _ => ∅, S) ∈ P ∧ c (fun _ => ∅, S) ≠ 0 ∧
      R ∣ c (fun _ => ∅, S) ∧ R.natAbs ≤ (c (fun _ => ∅, S)).natAbs := by
  let B := X.powerset.filter fun S => top P c S ≠ 0
  have hb : B.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),h0⟩⟩
  obtain ⟨S,hS,hmax⟩ := exists_max_image B Finset.card hb
  obtain ⟨_,ne⟩ := mem_filter.mp hS
  have pm : (fun _ => ∅, S) ∈ P := by
    by_contra no
    exact ne (by simp [top,no])
  have sub : S ⊆ X := inX _ pm
  have le : S.card ≤ D := by
    have he := hd _ pm
    simpa [cost] using he
  have roots : ∀ T ⊆ X, D ≤ T.card →
      axis (level (top P c) T) T.card S.card ((p : ℚ)/R) = 0 := by
    intro T ht hm
    have r := interpolated (P:=keep P T) (c:=c) (Y:=Y) (T:=T) (D:=D)
      (fun w hw => inY w (mem_filter.mp hw).1)
      (fun w hw => (mem_filter.mp hw).2)
      (fun w hw => hd w (mem_filter.mp hw).1) s z hs hz (by
        intro u hu
        obtain ⟨k,l,hk,hl,sk,zl,van⟩ := cover u hu
        refine ⟨k,l,hk,hl.trans hm,sk,zl,?_⟩
        intro U hU V vh vc
        rw [restrict_eq P c vh]
        exact van U hU V (vh.trans ht) vc) v
    rw [show (fun i => s i v) = (fun _ => 0) from funext vs, vz, ungroup,
      grouped _ _ _ S.card (fun W hw hn => hmax W
        (mem_filter.mpr ⟨mem_powerset.mpr (hw.trans ht),hn⟩))] at r
    exact r
  have nonempty : S ≠ ∅ := by
    intro eq
    subst S
    have flat := roots X (Subset.refl _) (by omega)
    simp [axis,level,fall] at flat
    exact h0 flat
  have hbnd := from_axis (m:=D) (by omega) le hr hp roots S sub rfl ne
  have hm : top P c S = c (fun _ => ∅, S) := ite_eq_left pm
  rw [hm] at ne hbnd
  exact ⟨S,sub,nonempty,pm,ne,hbnd⟩

#print axioms Equality.affine_lower
end Equality
