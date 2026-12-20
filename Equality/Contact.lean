module

public import Equality.Transition
public import Mathlib.Analysis.Convex.Topology

/-! A contact at an exposed point forces the two ends of a diameter
to move by equal and opposite vectors at the first tie. -/

open Set Metric
open scoped Pointwise

@[expose] public section

namespace TwoDistances
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
local notation "L" => E →ₗ[ℝ] ℝ

theorem Packed.bound (P : Packed S) (f : L) (b : ℝ) (h : ∀ z ∈ S-S, f z ≤ b)
    {u : E} (hu : ‖u‖ ≤ 1) : f u ≤ b := by
  have hv : S-S ⊆ {x | f x ≤ b} := fun x hx => h x hx
  exact convexHull_min hv (convex_halfSpace_le f.isLinear b)
    (P.hull (by rwa [mem_closedBall,dist_zero_right] : u ∈ closedBall (0:E) 1))

/-- The corner of the tile at x in the direction z must also meet a
different tile if a center x' lies strictly farther along the supporting
functional. Points just beyond that corner cannot belong to the tile at x. -/
theorem Packed.contact (P : Packed S) {x x' z : E} (hx : x ∈ S) (hx' : x' ∈ S)
    (hz : ‖z‖ ≤ 1) {l : L} (hl : ∀ u ∈ S-S, l u ≤ l z) (hxx : l x < l x') :
    ∃ j ∈ S, j ≠ x ∧ ‖z - (4:ℝ) • (j - x)‖ ≤ 1 := by
  let F := fun j : E => {u : E | ‖z - (4:ℝ) • (j - u)‖ ≤ 1}
  let U := ⋃ j ∈ S \ {x}, F j
  have hclosed : IsClosed U := by
    apply P.finite.sdiff.isClosed_biUnion
    intro j _
    exact isClosed_le (by fun_prop) continuous_const
  have hcov : openSegment ℝ x x' ⊆ U := by
    intro u hu
    have hv := segment_subset_convexHull hx hx' (openSegment_subset_segment ℝ _ _ hu)
    obtain ⟨j,hj,hju⟩ := P.cover u hv z hz
    have hne : j ≠ x := by
      rintro rfl
      have hle := P.bound l _ hl hju
      obtain ⟨a,b,_,hb,hab,rfl⟩ := hu
      simp only [map_add,map_sub,map_smul,smul_eq_mul] at hle
      nlinarith [mul_lt_mul_of_pos_left hxx hb, congrArg (fun t => t * l j) hab]
    refine mem_iUnion₂.mpr ⟨j,⟨hj,hne⟩,?_⟩
    change ‖z - (4:ℝ) • (j - u)‖ ≤ 1
    rwa [show z - (4:ℝ) • (j - u) = (4:ℝ) • (u-j) + z by module]
  have hxu : x ∈ U := closure_minimal hcov hclosed
    (segment_subset_closure_openSegment (left_mem_segment ℝ x x'))
  obtain ⟨j,⟨hj,hne⟩,hu⟩ := mem_iUnion₂.mp hxu
  exact ⟨j,hj,hne,hu⟩

/-- A full unit of motion is forced on each side by the half-unit
separation. The vector b goes from the old center to a touching center. -/
private theorem balance (g : L) {b u v : E}
    (hb : 1/2 ≤ ‖b‖) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hg : 0 < g b)
    (hp : g b • u = g u • b) (hq : g b • v = g v • b)
    (hs : 4 * g b ≤ g u + g v) : u = v := by
  have upper (w : E) (hw : ‖w‖ ≤ 1) (he : g b • w = g w • b) : g w ≤ 2 * g b := by
    have hh := congrArg norm he
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hg.le,Real.norm_eq_abs] at hh
    nlinarith [le_abs_self (g w), abs_nonneg (g w)]
  have eq : g u = g v := by linarith [upper u hu hp, upper v hv hq]
  have h1 : g b • u = g b • v := by rw [hp,hq,eq]
  exact smul_right_injective E hg.ne' h1

private theorem sum_of_move (P : Packed S) {x y x' y' : E} (hx : x ∈ S) (hy : y ∈ S)
    (hx' : x' ∈ S) (hy' : y' ∈ S) {f g : L} {t : ℝ}
    (T : Transition (S-S) f g t (x-y) (x'-y')) (hne : x ≠ x') :
    x + y = x' + y' := by
  let h := f + t • g
  obtain ⟨l,hl⟩ := T.new
  have hlt : l x < l x' := by
    have ht := hl (x-y') (sub_mem_sub hx hy') (by simpa using hne)
    rwa [map_sub,map_sub,sub_lt_sub_iff_right] at ht
  obtain ⟨j,hj,hjx,hc⟩ := P.contact hx hx' (P.diam x' hx' y' hy') hl.le hlt
  have he : h (x'-y') = h (x-y) := T.tied
  have hut := T.top (x'-y) (sub_mem_sub hx' hy)
  have hvt := T.top (x-y') (sub_mem_sub hx hy')
  have hjt := T.top (j-y) (sub_mem_sub hj hy)
  have hct := P.bound h _ T.top hc
  change h (x'-y) ≤ h (x-y) at hut
  change h (x-y') ≤ h (x-y) at hvt
  change h (j-y) ≤ h (x-y) at hjt
  simp only [map_sub,map_smul,smul_eq_mul] at he hut hvt hjt hct
  have hj0 : h (j-x) = 0 := by rw [map_sub]; linarith
  have hu0 : h (x'-x) = 0 := by rw [map_sub]; linarith
  have hv0 : h (y-y') = 0 := by rw [map_sub]; linarith
  have hfj : f (j-x) < 0 := by
    have hj' := T.old (j-y) (sub_mem_sub hj hy) (by simpa using hjx)
    rw [map_sub,map_sub] at hj'
    rw [map_sub]
    linarith
  have hfc := P.bound f _ T.old.le hc
  have hgj : 0 < g (j-x) := by
    apply pos_of_mul_pos_right _ T.pos.le
    change f (j-x) + t * g (j-x) = 0 at hj0
    linarith
  have hsum : 4 * g (j-x) ≤ g (x'-x) + g (y-y') := by
    apply le_of_mul_le_mul_left _ T.pos
    simp only [h,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at hj0 hu0 hv0
    simp only [map_sub,map_smul,smul_eq_mul] at hj0 hu0 hv0 hfc ⊢
    linarith
  have eq := balance g (P.sep j hj x hx hjx) (P.diam x' hx' x hx) (P.diam y hy y' hy') hgj
    (T.par t _ (sub_mem_sub hj hx) _ (sub_mem_sub hx' hx) hj0 hu0)
    (T.par t _ (sub_mem_sub hj hx) _ (sub_mem_sub hy hy') hj0 hv0) hsum
  exact sub_eq_zero.mp (by
    calc
      _ = (y-y') - (x'-x) := by abel
      _ = 0 := sub_eq_zero.mpr eq.symm)

theorem Packed.same_sum (P : Packed S) {x y x' y' : E} (hx : x ∈ S) (hy : y ∈ S)
    (hx' : x' ∈ S) (hy' : y' ∈ S) {f g : L} {t : ℝ}
    (T : Transition (S-S) f g t (x-y) (x'-y')) : x + y = x' + y' := by
  by_cases h : x = x'
  · have hn : y ≠ y' := by
      intro e
      exact T.better.ne (by rw [h,e])
    have hf := T.flip
    rw [neg_sub,neg_sub] at hf
    rw [add_comm x,add_comm x']
    exact sum_of_move P hy hx hy' hx' hf hn
  exact sum_of_move P hx hy hx' hy' T h

end TwoDistances
