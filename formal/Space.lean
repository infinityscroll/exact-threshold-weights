import Simplex
import Mathlib.Data.Fintype.Pi
open Finset
namespace Equality

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def deg (a : ι → ℕ) := ∑ i, a i

def basis (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) : Finset (ι → ℕ) :=
  (Fintype.piFinset (fun _ : ι => range (d+1))).filter fun a => deg a ≤ d

theorem mem_basis {a : ι → ℕ} {d : ℕ} : a ∈ basis ι d ↔ deg a ≤ d := by
  unfold basis
  rw [mem_filter]
  exact ⟨And.right, fun h => ⟨Fintype.mem_piFinset.mpr fun i => mem_range.mpr
    (Nat.lt_succ_of_le (le_trans (single_le_sum (f:=a) (fun _ _ => Nat.zero_le _) (mem_univ i)) h)), h⟩⟩

def Span (d : ℕ) (f : (ι → ℚ) → ℚ) : Prop :=
  ∃ c, ∀ v, f v = evaluate (basis ι d) c v

theorem rep {d : ℕ} {a : ι → ℕ} (ha : deg a ≤ d) : Span d (mono a) := by
  classical
  refine ⟨fun b => if a = b then 1 else 0, fun v => ?_⟩
  unfold evaluate
  simp only [ite_mul,one_mul,zero_mul]
  rw [sum_ite_eq_of_mem _ _ _ (mem_basis.mpr ha)]

theorem span_const {d : ℕ} (x : ℚ) : Span d (fun _ : ι → ℚ => x) := by
  classical
  have hm : (fun _ : ι => 0) ∈ basis ι d := mem_basis.mpr (by simp [deg])
  refine ⟨fun b => if (fun _ => 0) = b then x else 0, fun v => ?_⟩
  unfold evaluate
  simp only [ite_mul,zero_mul]
  rw [sum_ite_eq_of_mem _ _ _ hm]
  simp [mono,fall]

theorem Span.add {d : ℕ} {f g : (ι → ℚ) → ℚ} (hf : Span d f) (hg : Span d g) :
    Span d (fun v => f v + g v) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨fun i => a i + b i, fun v => ?_⟩
  simp only [ha,hb,evaluate,add_mul,sum_add_distrib]

theorem Span.scale {d : ℕ} {f : (ι → ℚ) → ℚ} (hf : Span d f) (x : ℚ) :
    Span d (fun v => x * f v) := by
  obtain ⟨a,ha⟩ := hf
  refine ⟨fun i => x * a i, fun v => ?_⟩
  simp only [ha,evaluate,mul_sum,mul_assoc]

theorem span_sum {κ : Type} {d : ℕ} (S : Finset κ) (f : κ → (ι → ℚ) → ℚ)
    (h : ∀ i ∈ S, Span d (f i)) : Span d (fun v => ∑ i ∈ S, f i v) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (span_const (ι:=ι) (d:=d) 0)
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem Span.up {m d : ℕ} {f : (ι → ℚ) → ℚ} (hf : Span m f) (le : m ≤ d) :
    Span d f := by
  obtain ⟨c,h⟩ := hf
  have he : f = fun v => ∑ i ∈ basis ι m, c i * mono i v := funext h
  rw [he]
  exact span_sum _ (fun i v => c i * mono i v)
    (fun i hi => (rep ((mem_basis.mp hi).trans le)).scale _)

def bump (a : ι → ℕ) (i : ι) := Function.update a i (a i + 1)

theorem bump_deg (a : ι → ℕ) (i : ι) : deg (bump a i) = deg a + 1 := by
  unfold deg
  rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ a (mem_univ i)]
  have eq : ∑ j ∈ univ.erase i, bump a i j = ∑ j ∈ univ.erase i, a j := by
    apply sum_congr rfl
    intro j hj
    exact Function.update_of_ne (mem_erase.mp hj).1 _ _
  rw [eq]
  simp [bump,add_assoc]

theorem bump_mono (a : ι → ℕ) (i : ι) (v : ι → ℚ) :
    v i * mono a v = mono (bump a i) v + a i * mono a v := by
  unfold mono
  have eq : ∏ j ∈ univ.erase i, fall (v j) (bump a i j) =
      ∏ j ∈ univ.erase i, fall (v j) (a j) := by
    apply prod_congr rfl
    intro j hj
    rw [bump, Function.update_of_ne (mem_erase.mp hj).1]
  rw [← prod_erase_mul _ (fun j => fall (v j) (a j)) (mem_univ i),
      ← prod_erase_mul _ (fun j => fall (v j) (bump a i j)) (mem_univ i),eq]
  have b : bump a i i = a i + 1 := Function.update_self _ _ _
  rw [b]
  have f : fall (v i) (a i + 1) = fall (v i) (a i) * (v i - a i) := prod_range_succ _ _
  rw [f]
  ring

theorem Span.times_var {d : ℕ} {f : (ι → ℚ) → ℚ} (hf : Span d f) (i : ι) :
    Span (d+1) (fun v => v i * f v) := by
  obtain ⟨c,h⟩ := hf
  simp_rw [h,evaluate,mul_sum]
  refine span_sum _ (fun a v => v i * (c a * mono a v)) ?_
  intro a ha
  have le := mem_basis.mp ha
  have high := rep (d:=d+1) (a:=bump a i) (by rw [bump_deg]; omega)
  have low := (rep (le.trans (Nat.le_succ _))).scale (a i)
  have req := (high.add low).scale (c a)
  simp_rw [← bump_mono] at req
  simpa only [mul_left_comm] using req

theorem Span.vanish {d : ℕ} {f : (ι → ℚ) → ℚ} (hf : Span d f)
    (h : ∀ u : ι → ℕ, (∑ i, u i) ≤ d → f (fun i => (u i : ℚ)) = 0)
    (v : ι → ℚ) : f v = 0 := by
  obtain ⟨c,hc⟩ := hf
  rw [hc]
  exact simplex (D:=d) (fun a ha => mem_basis.mp ha)
    (fun u hu => by rw [← hc]; exact h u hu) v

#print axioms Equality.Span.vanish
end Equality
