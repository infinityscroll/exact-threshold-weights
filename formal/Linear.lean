import Chain
open Finset
namespace Equality
variable {κ α β : Type} [Fintype κ] [DecidableEq κ] [DecidableEq α] [DecidableEq β]

def baseTerm : Term κ α β := (fun _ => ∅, ∅)
def early (i : κ) (x : α) : Term κ α β := (fun j => if j = i then {x} else ∅, ∅)
def late (x : β) : Term κ α β := (fun _ => ∅, {x})

omit [DecidableEq κ] in
theorem origin (P : Finset (Term κ α β)) (c : Term κ α β → ℤ) :
    polynomial P c (fun _ => ∅) ∅ = (top P c ∅ : ℚ) := by
  have other (w : Term κ α β) (_hw : w ∈ P) (hn : w ≠ baseTerm) :
      (c w : ℚ) * value w (fun _ => ∅) ∅ = 0 := by
    by_cases h : w.2 = ∅
    · have he : ∃ i, w.1 i ≠ ∅ := by
        by_contra! no
        exact hn (Prod.ext (funext no) h)
      obtain ⟨i,hi⟩ := he
      have hz : (∏ j, bit (w.1 j) ∅) = 0 := by
        apply prod_eq_zero (mem_univ i)
        simp [bit,hi]
      simp [value,hz]
    · simp [value,bit,h]
  unfold polynomial
  by_cases h : (baseTerm : Term κ α β) ∈ P
  · rw [sum_eq_single_of_mem _ h other]
    simp only [baseTerm] at h
    simp [baseTerm,top,h,value,bit]
  · rw [sum_eq_zero (fun w hw => other w hw (fun he => h (he ▸ hw)))]
    simp only [baseTerm] at h
    simp [top,h]

omit [Fintype κ] [DecidableEq α] [DecidableEq β] in
theorem earlier_eq {i j : κ} {x y : α} (he : early i x = (early j y : Term κ α β)) :
    i = j ∧ x = y := by
  have h := congrArg (fun w : Term κ α β => w.1 i) he
  by_cases hi : i = j
  · subst j
    simpa [early] using h
  · simp [early,hi] at h

def earlier (Y : κ → Finset α) : Finset (Term κ α β) :=
  univ.biUnion (fun i => (Y i).image (early i))

def linear (Y : κ → Finset α) (X : Finset β) : Finset (Term κ α β) :=
  insert baseTerm (earlier Y ∪ X.image late)

theorem linear_cases {Y : κ → Finset α} {X : Finset β} {w : Term κ α β}
    (hw : w ∈ linear Y X) :
    w = baseTerm ∨ (∃ i, ∃ x ∈ Y i, early i x = w) ∨ (∃ x ∈ X, late x = w) := by
  simpa [linear,earlier] using hw

def weights (a : κ → ℤ) (b : ℤ) (w : Term κ α β) : ℤ :=
  if w.2 ≠ ∅ then b else
    if w.1 = fun _ => ∅ then -1 else ∑ i, if w.1 i = ∅ then 0 else a i

omit [Fintype κ] [DecidableEq α] [DecidableEq β] in
theorem early_ne (i : κ) (x : α) :
    (early i x : Term κ α β).1 ≠ fun _ => ∅ := by
  intro h
  have he := congrFun h i
  simp [early] at he

theorem early_wt (a : κ → ℤ) (b : ℤ) (i : κ) (x : α) :
    weights a b (early i x : Term κ α β) = a i := by
  unfold weights
  rw [ite_eq_right (by simp [early]),ite_eq_right (early_ne i x),sum_eq_single i]
  · simp [early]
  · intro j _ hj
    simp [early,hj]
  · simp

theorem early_val (U : κ → Finset α) (V : Finset β) (i : κ) (x : α) :
    value (early i x) U V = if x ∈ U i then 1 else 0 := by
  unfold value
  rw [prod_eq_single i]
  · simp [bit,early]
  · intro j _ hj
    simp [early,bit,hj]
  · simp

theorem early_disjoint (Y : κ → Finset α) :
    (↑(univ : Finset κ) : Set κ).PairwiseDisjoint
      (fun i => (Y i).image (early i : α → Term κ α β)) := by
  intro i _ j _ h
  apply disjoint_left.mpr
  intro w hw hv
  obtain ⟨x,_,rfl⟩ := mem_image.mp hw
  obtain ⟨y,_,hy⟩ := mem_image.mp hv
  exact h (earlier_eq hy).1.symm

theorem sum_count {U Y : Finset α} (h : U ⊆ Y) (a : ℚ) :
    (∑ x ∈ Y, a * (if x ∈ U then 1 else 0)) = a * U.card := by
  simp only [← mul_sum,← sum_filter]
  have he : Y.filter (fun x => x ∈ U) = U := by
    ext x; simp only [mem_filter]; exact ⟨And.right, fun hx => ⟨h hx,hx⟩⟩
  simp [he]

theorem eval_linear {Y U : κ → Finset α} {X V : Finset β}
    (hu : ∀ i, U i ⊆ Y i) (hv : V ⊆ X) (a : κ → ℤ) (b : ℤ) :
    polynomial (linear Y X) (weights a b) U V =
    -1 + ((∑ i, (a i : ℚ) * (U i).card) + b * V.card) := by
  let f := fun w : Term κ α β => (weights a b w : ℚ) * value w U V
  have no : (baseTerm : Term κ α β) ∉ earlier Y ∪ X.image late := by
    intro h
    rcases mem_union.mp h with hw|hw
    · obtain ⟨i,_,h⟩ := mem_biUnion.mp hw
      obtain ⟨x,_,he⟩ := mem_image.mp h
      exact early_ne (β:=β) i x (congrArg Prod.fst he)
    · simp [late,baseTerm] at hw
  have dis : Disjoint (earlier Y) (X.image (late : β → Term κ α β)) := by
    apply disjoint_left.mpr
    intro w hw hv'
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hw
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    simp [early,late] at hv'
  have h₀ : f baseTerm = -1 := by simp [f,weights,baseTerm,value,bit]
  have h₁ : (∑ w ∈ earlier Y, f w) = ∑ i, (a i : ℚ) * (U i).card := by
    unfold earlier
    rw [sum_biUnion (early_disjoint (β:=β) Y)]
    refine sum_congr rfl ?_
    intro i _
    rw [sum_image (fun _ _ _ _ h => (earlier_eq h).2)]
    simp only [f,early_wt,early_val]
    exact sum_count (hu i) (a i : ℚ)
  have h₂ : (∑ w ∈ X.image late, f w) = (b : ℚ) * V.card := by
    rw [sum_image (by intro x _ y _ h; simpa [late] using h)]
    rw [← sum_count hv]
    refine sum_congr rfl ?_
    intro x _
    simp [f,weights,value,late,bit]
  change (∑ w ∈ insert baseTerm (earlier Y ∪ X.image late), f w) = _
  rw [sum_insert no,sum_union dis,h₀,h₁,h₂]

#print axioms Equality.origin
#print axioms Equality.eval_linear
end Equality
