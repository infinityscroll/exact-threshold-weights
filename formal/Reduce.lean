import Grid
open Finset
namespace Equality
variable {ι κ α β : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [DecidableEq α] [DecidableEq β]

def keep (P : Finset (Term κ α β)) (T : Finset β) :=
  P.filter (fun w => w.2 ⊆ T)

def top (P : Finset (Term κ α β)) (c : Term κ α β → ℤ) (S : Finset β) : ℤ :=
  if (fun _ => ∅, S) ∈ P then c (fun _ => ∅, S) else 0

omit [DecidableEq κ] in
theorem restrict_eq (P : Finset (Term κ α β)) (c : Term κ α β → ℤ) {V T : Finset β}
    (h : V ⊆ T) (U : κ → Finset α) : polynomial (keep P T) c U V = polynomial P c U V := by
  unfold polynomial keep
  apply sum_subset (filter_subset _ _)
  intro w hw no
  have hn : ¬ w.2 ⊆ V := fun hx => no (mem_filter.mpr ⟨hw,hx.trans h⟩)
  simp [value,bit,hn]

omit [DecidableEq κ] [DecidableEq α] [DecidableEq β] in
theorem zero_factor (w : Term κ α β) (Y : κ → Finset α) (T : Finset β)
    (x : ℚ) (h : w.1 ≠ fun _ => ∅) : averageTerm w Y T (fun _ => 0) x = 0 := by
  have hne : ∃ i, w.1 i ≠ ∅ := by
    by_contra! no; exact h (funext no)
  obtain ⟨i,hi⟩ := hne
  unfold averageTerm
  suffices (∏ j, fall 0 (w.1 j).card / fall (Y j).card (w.1 j).card) = 0 by rw [this,zero_mul]
  apply prod_eq_zero (mem_univ i)
  have hp : 0 < (w.1 i).card := card_pos.mpr (nonempty_iff_ne_empty.mpr hi)
  have hm : fall 0 (w.1 i).card = 0 := by
    apply prod_eq_zero (mem_range.mpr hp)
    simp
  rw [hm,zero_div]

omit [DecidableEq κ] in
theorem ungroup (P : Finset (Term κ α β)) (c : Term κ α β → ℤ)
    (Y : κ → Finset α) (T : Finset β) (x : ℚ) :
    Q (keep P T) c Y T (fun _ => 0) x =
      ∑ S ∈ T.powerset, (top P c S : ℚ) * fall x S.card / fall T.card S.card := by
  let f : Term κ α β → ℚ := fun w => c w * averageTerm w Y T (fun _ => 0) x
  have emp : ∀ w : Term κ α β, f w ≠ 0 → w.1 = fun _ => ∅ := by
    intro w hw
    by_contra h
    exact hw (by simp [f,zero_factor w Y T x h])
  have pure : ∀ S : Finset β, f (fun _ => ∅, S) =
      c (fun _ => ∅, S) * fall x S.card / fall T.card S.card := by
    intro S
    simp [f,averageTerm,fall,mul_div_assoc]
  change (∑ w ∈ keep P T, f w) = _
  refine sum_bij_ne_zero (fun w _ _ => w.2) ?_ ?_ ?_ ?_
  · intro w hw _
    exact mem_powerset.mpr (mem_filter.mp hw).2
  · intro w _ hw v _ hv he
    exact Prod.ext ((emp w hw).trans (emp v hv).symm) he
  · intro S hs hx
    have hm : (fun _ => ∅, S) ∈ P := by
      by_contra hn
      exact hx (by simp [top,hn])
    refine ⟨(fun _ => ∅, S), mem_filter.mpr ⟨hm,mem_powerset.mp hs⟩,?_,rfl⟩
    rw [pure]
    simpa only [top,ite_eq_left hm] using hx
  · rintro ⟨a,S⟩ h hne
    have he : a = fun _ => ∅ := emp _ hne
    subst a
    have hm := (mem_filter.mp h).1
    rw [pure]
    simp only [top,ite_eq_left hm]

omit [DecidableEq β] in
theorem grouped (a : Finset β → ℤ) (T : Finset β) (x : ℚ) (J : ℕ)
    (hi : ∀ S ⊆ T, a S ≠ 0 → S.card ≤ J) :
    (∑ S ∈ T.powerset, (a S : ℚ) * fall x S.card / fall T.card S.card) =
    axis (level a T) T.card J x := by
  let B := T.powerset.filter fun S => S.card ≤ J
  let f : Finset β → ℚ := fun S => (a S : ℚ) * fall x S.card / fall T.card S.card
  have hsub : (∑ S ∈ B, f S) = ∑ S ∈ T.powerset, f S := by
    apply sum_subset (filter_subset _ _)
    intro S hs hn
    have he : a S = 0 := by
      by_contra ne
      exact hn (mem_filter.mpr ⟨hs,hi S (mem_powerset.mp hs) ne⟩)
    simp [f,he]
  have hm : ∀ S ∈ B, S.card ∈ range (J+1) :=
    fun S hs => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hs).2)
  change (∑ S ∈ T.powerset, f S) = _
  rw [← hsub,← sum_fiberwise_of_maps_to (g:=Finset.card) hm f]
  unfold axis
  refine sum_congr rfl ?_
  intro j hj
  have le := Nat.le_of_lt_succ (mem_range.mp hj)
  have seteq : B.filter (fun S => S.card = j) = T.powersetCard j := by
    ext S
    simp only [B,mem_filter,mem_powerset,mem_powersetCard]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2 ▸ le⟩,h.2⟩⟩
  rw [seteq]
  unfold level
  rw [Int.cast_sum,sum_mul,sum_div]
  refine sum_congr rfl ?_
  intro S hs
  simp only [f,(mem_powersetCard.mp hs).2]

#print axioms Equality.ungroup
#print axioms Equality.grouped
end Equality
