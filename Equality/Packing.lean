module

public import Sharpness

/-! Equality in the volume comparison gives two set inclusions.
We use the open-set Brunn–Minkowski inequality already in TwoDistances. -/

open Set Metric MeasureTheory Measure
open scoped Pointwise ENNReal

@[expose] public section

namespace TwoDistances

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The two rigidity properties of a saturated packing of quarter-balls. -/
structure Packed (S : Set E) : Prop where
  finite : S.Finite
  nonempty : S.Nonempty
  diam : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ 1
  sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1/2 ≤ ‖x - y‖
  hull : closedBall (0 : E) 1 ⊆ convexHull ℝ (S - S)
  cover : ∀ u ∈ convexHull ℝ S, ∀ z : E, ‖z‖ ≤ 1 →
    ∃ x ∈ S, ‖(4:ℝ) • (u - x) + z‖ ≤ 1

variable [FiniteDimensional ℝ E]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem full_open {U V F : Set E} [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (hu : IsOpen U) (hf : IsClosed F)
    (hv : V ⊆ F) (hvu : V ⊆ U) (he : μ U ≤ μ V) (hfin : μ V ≠ ∞) :
    closure U ⊆ F := by
  apply closure_minimal _ hf
  intro x hx
  by_contra h
  have ho := hu.sdiff hf
  have hp := ho.measure_pos μ (show (U \ F).Nonempty from ⟨x,hx,h⟩)
  have hdis : Disjoint V (U \ F) := Set.disjoint_left.mpr fun _ hy hz => hz.2 (hv hy)
  have hl := ENNReal.lt_add_right hfin hp.ne'
  rw [← measure_union hdis ho.measurableSet] at hl
  exact hl.not_ge ((measure_mono (union_subset hvu sdiff_subset)).trans he)

private theorem hull_of_expansion {S : Set E} (hf : S.Finite)
    (hex : closedBall (0 : E) (3/4) ⊆
      (1/2 : ℝ) • convexHull ℝ (S - S) + closedBall (0 : E) (1/4)) :
    closedBall (0 : E) 1 ⊆ convexHull ℝ (S - S) := by
  let _ := FiniteDimensional.proper ℝ E
  intro x hx
  by_contra h
  obtain ⟨f,b,hb,hx'⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    ((hf.sub hf).isCompact_convexHull ℝ).isClosed h
  obtain ⟨y,hy,hmax⟩ := (isCompact_closedBall (0:E) 1).exists_isMaxOn ⟨x,hx⟩ f.continuous.continuousOn
  have hh : (3/4:ℝ) • y ∈ closedBall (0 : E) (3/4) := by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    rw [mem_closedBall, dist_zero_right] at hy
    linarith
  obtain ⟨_,hu0,v,hv,heq⟩ := mem_add.mp (hex hh)
  obtain ⟨u,hu,rfl⟩ := mem_smul_set.mp hu0
  have hv' : (4:ℝ) • v ∈ closedBall (0:E) 1 := by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    rw [mem_closedBall, dist_zero_right] at hv
    linarith
  have h1 := congrArg f heq
  have h2 : f ((4:ℝ) • v) ≤ f y := hmax hv'
  have h3 : f x ≤ f y := hmax hx
  simp only [map_add, map_smul, smul_eq_mul] at h1 h2
  linarith [hb u hu]

private theorem packing_measure [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (s : Finset E)
    (hd : ∀ x ∈ s, ∀ y ∈ s, ‖x - y‖ ≤ 1)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1/2 ≤ dist x y)
    (hc : 3 ^ Module.finrank ℝ E ≤ s.card) :
    closedBall (0 : E) 1 ⊆ convexHull ℝ ((s : Set E) - (s : Set E)) ∧
    ∀ u ∈ convexHull ℝ (s : Set E), ∀ z : E, ‖z‖ ≤ 1 →
      ∃ x ∈ s, ‖(4:ℝ) • (u - x) + z‖ ≤ 1 := by
  let _ := FiniteDimensional.proper ℝ E
  let S : Set E := s
  let P := convexHull ℝ S
  let W := P + ball (0 : E) (1/4)
  let V := thick s (1/2)
  let M := mix (1/2) W
  let D := convexHull ℝ (S - S)
  have hD : D ⊆ closedBall (0:E) 1 := by
    apply convexHull_min _ (convex_closedBall _ _)
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hz
    rw [mem_closedBall, dist_zero_right]
    exact hd _ hx _ hy
  have hopen : IsOpen W := IsOpen.add_left isOpen_ball
  have hv : V ⊆ W := by
    intro z hz
    obtain ⟨x,hx,hz⟩ := Set.mem_iUnion₂.mp hz
    refine mem_add.mpr ⟨x,subset_convexHull ℝ S hx,z-x,?_,by abel⟩
    rw [mem_ball, dist_zero_right, ← dist_eq_norm]
    norm_num at hz ⊢
    exact hz
  have hm (z : E) (hz : z ∈ M) :
      ∃ u ∈ D, ∃ v ∈ ball (0:E) (1/4), (1/2:ℝ) • u + v = z := by
    obtain ⟨_,hx0,_,hy0,rfl⟩ := mix_mem hz
    obtain ⟨x,hx,a,ha,rfl⟩ := mem_add.mp hx0
    obtain ⟨y,hy,b,hb,rfl⟩ := mem_add.mp hy0
    refine ⟨x-y,?_,(1/2:ℝ) • (a-b),?_,by module⟩
    · rw [show D = P - P from convexHull_sub _ _]
      exact sub_mem_sub hx hy
    · rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
      rw [mem_ball, dist_zero_right] at ha hb
      linarith [norm_sub_le a b]
  have hs : M ⊆ ball (0:E) (3/4) := by
    intro z hz
    obtain ⟨u,hu,v,hv,rfl⟩ := hm z hz
    rw [mem_ball, dist_zero_right]
    apply lt_of_le_of_lt (norm_add_le _ _)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    rw [mem_ball, dist_zero_right] at hv
    have hu' := hD hu
    rw [mem_closedBall, dist_zero_right] at hu'
    linarith
  have he : μ (ball (0:E) (3/4)) ≤ μ V := by
    rw [show (3:ℝ)/4 = 3 * (1/2/2) by norm_num, addHaar_ball_mul_of_pos μ _ (by norm_num : (0:ℝ)<3),
      show V = thick s (1/2) from rfl, thick_vol μ hsep]
    apply mul_le_mul_left
    rw [← Nat.cast_ofNat (R:=ℝ) (n:=3), ← Nat.cast_pow, ENNReal.ofReal_natCast]
    exact Nat.cast_le.mpr hc
  have hbm : μ W ≤ μ M := measure_mix μ (t:=1/2) (by norm_num) (by norm_num) hopen
  have hvf : μ V ≠ ∞ :=
    ((measure_mono hv).trans_lt (hbm.trans_lt ((measure_mono hs).trans_lt measure_ball_lt_top))).ne
  constructor
  · apply hull_of_expansion s.finite_toSet
    rw [← closure_ball _ (by norm_num : (3:ℝ)/4 ≠ 0)]
    have hDc := (s.finite_toSet.sub s.finite_toSet).isCompact_convexHull ℝ
    refine full_open μ isOpen_ball ((hDc.smul (1/2:ℝ)).add (isCompact_closedBall _ _)).isClosed
      ?_ hs (he.trans ((measure_mono hv).trans hbm))
      ((measure_mono hs).trans_lt measure_ball_lt_top).ne
    intro z hz
    obtain ⟨u,hu,v,hv,rfl⟩ := hm z hz
    exact add_mem_add (smul_mem_smul_set hu) (ball_subset_closedBall hv)
  · let F : Set E := ⋃ x ∈ s, closedBall x (1/4)
    have hf : IsClosed F := isClosed_biUnion_finset (fun _ _ => isClosed_closedBall)
    have hVF : V ⊆ F := by
      intro z hz
      obtain ⟨x,hx,hz⟩ := Set.mem_iUnion₂.mp hz
      refine Set.mem_iUnion₂.mpr ⟨x,hx,ball_subset_closedBall ?_⟩
      norm_num at hz ⊢
      exact hz
    have hfull := full_open μ hopen hf hVF hv (hbm.trans ((measure_mono hs).trans he)) hvf
    intro u hu z hz
    have hz' : (1/4:ℝ) • z ∈ closure (ball (0:E) (1/4)) := by
      rw [closure_ball _ (by norm_num), mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
      linarith
    have hp : u + (1/4:ℝ) • z ∈ closure W := by
      apply closure_mono (show (fun a : E => u+a) '' ball (0:E) (1/4) ⊆ W by
        rintro _ ⟨a,ha,rfl⟩
        exact add_mem_add hu ha)
      exact mem_closure_image (continuous_const.add continuous_id).continuousAt hz'
    obtain ⟨x,hx,hx'⟩ := Set.mem_iUnion₂.mp (hfull hp)
    refine ⟨x,hx,?_⟩
    rw [mem_closedBall, dist_eq_norm] at hx'
    rw [show (4:ℝ) • (u-x) + z = (4:ℝ) • (u + (1/4:ℝ) • z - x) by module,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    linarith

/-- Only the separation and diameter bounds are needed at the critical ratio.
A lower bound on the number of centers suffices. -/
theorem packed_of_large (S : Set E) (hf : S.Finite)
    (hd : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ 1)
    (hs : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1/2 ≤ ‖x - y‖)
    (hc : 3 ^ Module.finrank ℝ E ≤ S.ncard) : Packed S := by
  let _ := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  have hne := Set.nonempty_of_ncard_ne_zero (lt_of_lt_of_le (by positivity) hc).ne'
  rw [Set.ncard_eq_toFinset_card S hf] at hc
  have hv := packing_measure (Measure.addHaar : Measure E) hf.toFinset
    (fun x hx y hy => hd x (hf.mem_toFinset.mp hx) y (hf.mem_toFinset.mp hy))
    (fun x hx y hy hn => by
      rw [dist_eq_norm]
      exact hs x (hf.mem_toFinset.mp hx) y (hf.mem_toFinset.mp hy) hn) hc
  simp only [hf.coe_toFinset, hf.mem_toFinset] at hv
  exact ⟨hf,hne,hd,hs,hv.1,hv.2⟩

end TwoDistances
