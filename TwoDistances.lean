module

public import ConvexGeom.Volume.BrunnMinkowski
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring

/-!
# Two distances in a finite-dimensional normed space

A proof of the cardinality assertion of Swanepoel's Conjecture 1 at k = 2.
The radius r is measured in units of the longer distance. When r < 1/2
we get the stronger upper bound (3 - r)^d.
The Brunn–Minkowski input is from Yegor Gorodzha's ConvexGeom.
-/

open MeasureTheory Measure Metric
open scoped Pointwise ENNReal

@[expose] public section

namespace TwoDistances

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The two copies of the set vary independently. -/
def mix (t : ℝ) (A : Set E) : Set E :=
  (1 - t) • A + t • (-A)

theorem mix_open {t : ℝ} (ht : t < 1) {A : Set E} (hA : IsOpen A) : IsOpen (mix t A) :=
  IsOpen.add_right (hA.smul₀ (sub_pos.mpr ht).ne')

theorem mix_mem {p : E} {t : ℝ} {A : Set E} (hp : p ∈ mix t A) :
    ∃ x ∈ A, ∃ y ∈ A, (1-t) • x - t • y = p := by
  obtain ⟨_, ha, _, hb, rfl⟩ := Set.mem_add.mp hp
  obtain ⟨x, hx, rfl⟩ := Set.mem_smul_set.mp ha
  obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hb
  exact ⟨x, hx, -y, Set.mem_neg.mp hy, by rw [smul_neg, sub_neg_eq_add]⟩

section Volume

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Transfer multiplicative Brunn–Minkowski through a linear equivalence.
No Euclidean property of the original norm is assumed. -/
theorem measure_mix {t : ℝ} (ht : 0 < t) (ht' : t < 1) {A : Set E} (hA : IsOpen A) :
    μ A ≤ μ (mix t A) := by
  let X := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have hd : Module.finrank ℝ X = Module.finrank ℝ E := finrank_euclideanSpace_fin
  let e : E ≃L[ℝ] X := ContinuousLinearEquiv.ofFinrankEq hd.symm
  let ν := μ.map e
  have : ν.IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  have hmap (S : Set E) : ν (e '' S) = μ S := by
    have h := e.toHomeomorph.measurableEmbedding.map_apply μ (e '' S)
    change ν (e '' S) = μ (e ⁻¹' (e '' S)) at h
    rwa [e.injective.preimage_image] at h
  have hs (a : ℝ) (S : Set E) : e '' (a • S) = a • (e '' S) := by
    ext z
    constructor
    · rintro ⟨_, h, rfl⟩
      obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp h
      exact Set.mem_smul_set.mpr ⟨e y, ⟨y, hy, rfl⟩, (map_smul e a y).symm⟩
    · intro h
      obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := Set.mem_smul_set.mp h
      exact ⟨a • y, Set.mem_smul_set.mpr ⟨y, hy, rfl⟩, map_smul e a y⟩
  have ha : IsOpen (e '' A) := e.toHomeomorph.isOpenMap A hA
  have hh := ConvexGeom.brunn_minkowski_mul_addHaar ν ha.measurableSet
    ha.neg.measurableSet ht ht' (mix_open ht' ha).measurableSet
  rw [measure_neg, ← ENNReal.rpow_add_of_nonneg (1-t) t (by linarith) ht.le,
    sub_add_cancel, ENNReal.rpow_one] at hh
  rw [← hmap A, ← hmap (mix t A), mix, Set.image_add, hs, hs, Set.image_neg]
  exact hh

noncomputable def thick (s : Finset E) (r : ℝ) : Set E := ⋃ x ∈ s, ball x (r/2)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem thick_open (s : Finset E) (r : ℝ) : IsOpen (thick s r) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem thick_vol {s : Finset E} {r : ℝ}
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → r ≤ dist x y) :
    μ (thick s r) = (s.card : ℝ≥0∞) * μ (ball 0 (r/2)) := by
  have disj : (↑s : Set E).PairwiseDisjoint (fun x => ball x (r/2)) := by
    intro x hx y hy hxy
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have h1 := mem_ball.mp hz
    have h2 := mem_ball.mp hz'
    rw [dist_comm] at h1
    linarith [h x hx y hy hxy, dist_triangle x z y]
  rw [thick, measure_biUnion_finset disj (fun _ _ => isOpen_ball.measurableSet)]
  simp_rw [addHaar_ball_center μ]
  simp

theorem size_bound {s : Finset E} {r k : ℝ} (hr : 0 < r) (hk : 0 < k)
    {A : Set E} (hA : IsOpen A) (hv : (s.card : ℝ≥0∞) * μ (ball 0 (r/2)) ≤ μ A)
    (hd : ∀ x ∈ A, ∀ y ∈ A, dist x y < k*r) :
    (s.card : ℝ) ≤ k ^ Module.finrank ℝ E := by
  have hh : mix (1/2) A ⊆ ball 0 (k*(r/2)) := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mix_mem hz
    rw [mem_ball, dist_zero_right, show (1:ℝ)-1/2=1/2 by norm_num,
      ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
      ← dist_eq_norm]
    linarith [hd x hx y hy]
  have h := hv.trans ((measure_mix μ (t:=1/2) (by norm_num) (by norm_num) hA).trans
    (measure_mono hh))
  rw [addHaar_ball_mul_of_pos μ _ hk] at h
  have hp := measure_ball_pos μ (0:E) (show 0 < r/2 by linarith)
  have hf : μ (ball 0 (r/2)) < ∞ := measure_ball_lt_top
  have h' := (ENNReal.mul_le_mul_iff_left hp.ne' hf.ne).mp h
  apply (ENNReal.ofReal_le_ofReal_iff (pow_nonneg hk.le _)).mp
  rw [ENNReal.ofReal_natCast]
  exact h'

end Volume

/-- Inclusive diagonal convention simplifies the passage to subsets. -/
def Gap (s : Finset E) (r : ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x = y ∨ dist x y = r ∨ dist x y = 1

section Geometry

variable {s : Finset E} {r : ℝ}

omit [NormedSpace ℝ E] in
theorem Gap.diam (h : Gap s r) (hr : r ≤ 1)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) : dist x y ≤ 1 := by
  rcases h x hx y hy with rfl|hxy|hxy
  · simp
  · exact hxy.le.trans hr
  · exact hxy.le

omit [NormedSpace ℝ E] in
theorem Gap.sep (h : Gap s r) (hr : r ≤ 1)
    (x : E) (hx : x ∈ s) (y : E) (hy : y ∈ s) (hne : x ≠ y) : r ≤ dist x y := by
  rcases (h x hx y hy).resolve_left hne with hxy|hxy
  · exact hxy.ge
  · exact hr.trans hxy.ge

omit [NormedSpace ℝ E] in
theorem Gap.clique (h : Gap s r) (hr : 0 < r) (hs : r < 1/2)
    {x y z : E} (hx : x ∈ s) (_hy : y ∈ s) (hz : z ∈ s)
    (hxy : dist x y ≤ r) (hyz : dist y z ≤ r) : dist x z ≤ r := by
  rcases h x hx z hz with rfl|he|he
  · simpa using hr.le
  · exact he.le
  · linarith [dist_triangle x y z]

/-- A point in the mixed set comes from one short pair of centres. -/
def Built (s : Finset E) (r : ℝ) (p : E) : Prop :=
  ∃ x ∈ s, ∃ z ∈ s, dist x z ≤ r ∧ ∃ u ∈ ball x (r/2), ∃ v ∈ ball z (r/2),
    (1 - (1-r)/2) • u - ((1-r)/2) • v = p

omit [NormedSpace ℝ E] in
theorem balls_upper {x y u v : E} {d : ℝ}
    (hu : u ∈ ball x (r/2)) (hv : v ∈ ball y (r/2)) (hxy : dist x y ≤ d) :
    ‖u - v‖ < d+r := by
  rw [← dist_eq_norm]
  have h := mem_ball.mp hv
  rw [dist_comm] at h
  linarith [mem_ball.mp hu, dist_triangle u x y, dist_triangle u y v]

/-- Mixed sets belonging to different classes remain disjoint. -/
theorem apart {a b : Finset E} (h : Gap s r) (hr : 0 < r) (hs : r < 1/2)
    (ha : a ⊆ s) (hb : b ⊆ s)
    (hsep : ∀ x ∈ a, ∀ y ∈ b, dist x y = 1) {p : E}
    (ha' : Built a r p) (hb' : Built b r p) : False := by
  obtain ⟨x,hx,z,hz,_,u,hu,v,hv,rfl⟩ := ha'
  obtain ⟨y,hy,w,hw,_,u',hu',v',hv',hp⟩ := hb'
  have hu0 : 1-r < ‖u-u'‖ := by
    rw [← dist_eq_norm]
    have hl := mem_ball.mp hu
    rw [dist_comm] at hl
    linarith [mem_ball.mp hu', dist_triangle x u u', dist_triangle x u' y,
      hsep x hx y hy]
  have hv0 := balls_upper hv hv' (h.diam (by linarith) (ha hz) (hb hw))
  have he : (1-(1-r)/2) • (u-u') = ((1-r)/2) • (v-v') := by
    rw [smul_sub, smul_sub]
    apply sub_eq_zero.mp
    calc
      _ = ((1-(1-r)/2) • u - ((1-r)/2) • v) -
          ((1-(1-r)/2) • u' - ((1-r)/2) • v') := by abel
      _ = 0 := sub_eq_zero.mpr hp.symm
  have hn := congrArg norm he
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ 1-(1-r)/2),
    Real.norm_of_nonneg (by linarith : 0 ≤ (1-r)/2)] at hn
  nlinarith [mul_lt_mul_of_pos_left hu0 (by linarith : 0 < 1-(1-r)/2),
    mul_lt_mul_of_pos_left hv0 (by linarith : 0 < (1-r)/2)]

/-- The diameter estimate uses the short-pair hypothesis inside each mix. -/
theorem built_diam (h : Gap s r) (hr : 0 < r) (hs : r < 1/2)
    {p q : E} (hp : Built s r p) (hq : Built s r q) : dist p q < (3-r)*r := by
  obtain ⟨x,hx,z,_,hxz,u,hu,v,hv,rfl⟩ := hp
  obtain ⟨y,hy,w,_,hyw,u',hu',v',hv',rfl⟩ := hq
  have h0 := balls_upper hu hu' (h.diam (by linarith) hx hy)
  have h1 := balls_upper hu hv hxz
  have h2 := balls_upper hu' hv' hyw
  let t := (1-r)/2
  have ht : 0 < t := by dsimp [t]; linarith
  have eq : (1-t) • u - t • v - ((1-t) • u' - t • v') =
      r • (u-u') + t • (u-v) - t • (u'-v') := by
    dsimp [t]
    module
  rw [dist_eq_norm, eq]
  apply lt_of_le_of_lt (norm_sub_le _ _)
  apply lt_of_le_of_lt (add_le_add_left (norm_add_le _ _) _)
  rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hr.le, Real.norm_of_nonneg ht.le]
  have e := add_lt_add (add_lt_add (mul_lt_mul_of_pos_left h0 hr)
    (mul_lt_mul_of_pos_left h1 ht)) (mul_lt_mul_of_pos_left h2 ht)
  dsimp [t] at *
  linarith

end Geometry

/-- The statement explicitly tracks which original points generated each mixed point. -/
theorem grow [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {r : ℝ} (hr : 0 < r) (hs : r < 1/2)
    (s : Finset E) (h : Gap s r) :
    ∃ U : Set E, IsOpen U ∧ (∀ p ∈ U, Built s r p) ∧
      (s.card : ℝ≥0∞) * μ (ball 0 (r/2)) ≤ μ U := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hne : s.Nonempty
    · obtain ⟨x,hx⟩ := hne
      let a := s.filter (fun y => dist x y ≤ r)
      have ha : a ⊆ s := Finset.filter_subset _ _
      have han : a.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx, by simpa using hr.le⟩⟩
      let b := s \ a
      have hb : b ⊆ s := Finset.sdiff_subset
      have hsep : ∀ y ∈ a, ∀ z ∈ b, dist y z = 1 := by
        intro y hy z hz
        have hxy : dist x y ≤ r := (Finset.mem_filter.mp hy).2
        by_contra he
        have hyz : dist y z ≤ r := by
          rcases h y (ha hy) z (hb hz) with rfl | he' | he'
          · simpa using hr.le
          · exact he'.le
          · exact (he he').elim
        exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr
          ⟨hb hz, h.clique hr hs hx (ha hy) (hb hz) hxy hyz⟩)
      obtain ⟨V, hoV, hpV, hvV⟩ := ih b (Finset.sdiff_ssubset ha han)
        (fun u hu v hv => h u (hb hu) v (hb hv))
      let t := (1-r)/2
      have ht : 0 < t := by dsimp [t]; linarith
      have ht' : t < 1 := by dsimp [t]; linarith
      let W := mix t (thick a r)
      have hoW : IsOpen W := mix_open ht' (thick_open a r)
      have hpW (p : E) (hp : p ∈ W) : Built a r p := by
        obtain ⟨u,hu,v,hv,rfl⟩ := mix_mem hp
        obtain ⟨y,hy,hy'⟩ := Set.mem_iUnion₂.mp hu
        obtain ⟨z,hz,hz'⟩ := Set.mem_iUnion₂.mp hv
        have hyx := (Finset.mem_filter.mp hy).2
        rw [dist_comm] at hyx
        have hxz := (Finset.mem_filter.mp hz).2
        exact ⟨y,hy,z,hz,h.clique hr hs (ha hy) hx (ha hz) hyx hxz,u,hy',v,hz',rfl⟩
      have hvW : (a.card : ℝ≥0∞) * μ (ball 0 (r/2)) ≤ μ W := by
        have ha' : Gap a r := fun y hy z hz => h y (ha hy) z (ha hz)
        rw [← thick_vol μ (ha'.sep (by linarith))]
        exact measure_mix μ ht ht' (thick_open a r)
      have hdis : Disjoint V W := Set.disjoint_left.mpr fun {p} hv hw =>
        apart h hr hs ha hb hsep (hpW p hw) (hpV p hv)
      refine ⟨V ∪ W, hoV.union hoW, ?_, ?_⟩
      · intro p hp
        rcases hp with hp|hp
        · obtain ⟨y,hy,z,hz,he⟩ := hpV p hp
          exact ⟨y,hb hy,z,hb hz,he⟩
        · obtain ⟨y,hy,z,hz,he⟩ := hpW p hp
          exact ⟨y,ha hy,z,ha hz,he⟩
      · have hc : b.card + a.card = s.card := Finset.card_sdiff_add_card_eq_card ha
        rw [measure_union hdis hoW.measurableSet, ← hc, Nat.cast_add, add_mul]
        exact add_le_add hvV hvW
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      exact ⟨∅, isOpen_empty, by simp, by simp⟩

section Result

variable [FiniteDimensional ℝ E] {r : ℝ} (s : Finset E)

/-- Stronger estimate in the separated case. -/
theorem separated (hr : 0 < r) (hs : r < 1/2)
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → dist x y = r ∨ dist x y = 1) :
    (s.card : ℝ) ≤ (3-r)^Module.finrank ℝ E := by
  let _ := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  have hg : Gap s r := fun x hx y hy => or_iff_not_imp_left.mpr (h x hx y hy)
  obtain ⟨A,ho,hb,hv⟩ := grow (Measure.addHaar : Measure E) hr hs s hg
  exact size_bound (Measure.addHaar : Measure E) hr (by linarith : 0 < 3-r) ho hv
    (fun _ hp _ hq => built_diam hg hr hs (hb _ hp) (hb _ hq))

theorem dense (hr : 1/2 ≤ r) (hs : r ≤ 1)
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → dist x y = r ∨ dist x y = 1) :
    (s.card : ℝ) ≤ (1+1/r)^Module.finrank ℝ E := by
  let _ := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  have hp : 0 < r := by linarith
  have hg : Gap s r := fun x hx y hy => or_iff_not_imp_left.mpr (h x hx y hy)
  refine size_bound (Measure.addHaar : Measure E) hp (by positivity : 0 < 1+1/r)
    (thick_open s r) (thick_vol _ (hg.sep hs)).ge ?_
  intro u hu v hv
  obtain ⟨x,hx,hx'⟩ := Set.mem_iUnion₂.mp hu
  obtain ⟨y,hy,hy'⟩ := Set.mem_iUnion₂.mp hv
  rw [dist_eq_norm, add_mul, one_mul, one_div, inv_mul_cancel₀ hp.ne', add_comm r]
  exact balls_upper hx' hy' (hg.diam hs hx hy)

/-- Swanepoel's two-distance cardinality bound, in units of the longer distance. -/
theorem cardinality (hr : 0 < r) (hs : r ≤ 1)
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → dist x y = r ∨ dist x y = 1) :
    s.card ≤ 3 ^ Module.finrank ℝ E := by
  suffices hh : (s.card : ℝ) ≤ 3 ^ Module.finrank ℝ E by exact_mod_cast hh
  rcases lt_or_ge r (1/2) with hlt|hge
  · exact (separated s hr hlt h).trans
      (pow_le_pow_left₀ (by linarith) (by linarith) _)
  · have hdiv : (1:ℝ)/r ≤ 2 := (div_le_iff₀ hr).mpr (by linarith)
    exact (dense s hge hs h).trans
      (pow_le_pow_left₀ (by positivity) (by linarith) _)

/-- No normalization of the distances is required. The one-distance case a = b is included. -/
theorem swanepoel {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → dist x y = a ∨ dist x y = b) :
    s.card ≤ 3 ^ Module.finrank ℝ E := by
  classical
  have hb := ha.trans_le hab
  let f : E → E := fun x => b⁻¹ • x
  have hin : Function.Injective f := by
    intro x y he
    have hc := congrArg (fun z : E => b • z) he
    simpa [f, smul_smul, hb.ne'] using hc
  rw [← Finset.card_image_of_injective s hin]
  apply cardinality _ (div_pos ha hb) ((div_le_one hb).mpr hab)
  intro x hx y hy hne
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
  change dist (b⁻¹ • u) (b⁻¹ • v) = a / b ∨ dist (b⁻¹ • u) (b⁻¹ • v) = 1
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hb).le,
    ← dist_eq_norm]
  rcases h u hu v hv (fun he => hne (congrArg f he)) with he|he
  · left
    rw [he, div_eq_mul_inv, mul_comm]
  · right
    rw [he, inv_mul_cancel₀ hb.ne']

end Result
end TwoDistances
