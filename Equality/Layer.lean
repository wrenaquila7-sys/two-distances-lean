module

public import Equality.Facet

/-! A facet inherits a covering. Measuring it in the supporting hyperplane
produces a saturated packing for the induced norm in one lower dimension. -/

open Set Metric MeasureTheory Measure
open scoped Pointwise ENNReal

@[expose] public section

namespace TwoDistances
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} {c : E}

/-- Covering a triple requires at least 3^d translates. Overlaps are allowed. -/
theorem cover_count [FiniteDimensional ℝ E] {K : Set E} (hi : (interior K).Nonempty)
    {R : ℝ} (hb : K ⊆ closedBall (0:E) R) (hs : S.Finite)
    (hc : ∀ z ∈ K, ∃ x ∈ S, (3:ℝ) • z - (4:ℝ) • x ∈ K) :
    3 ^ Module.finrank ℝ E ≤ S.ncard := by
  let _ := FiniteDimensional.proper ℝ E
  let _ := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  let μ := (Measure.addHaar : Measure E)
  have hp := μ.measure_pos_of_nonempty_interior hi
  have hf : μ K < ∞ := (measure_mono hb).trans_lt measure_closedBall_lt_top
  let tile := fun x : E => (fun u => u + -((4:ℝ) • x)) ⁻¹' K
  have cov : (3:ℝ) • K ⊆ ⋃ x ∈ hs.toFinset, tile x := by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := mem_smul_set.mp hw
    obtain ⟨x,hx,he⟩ := hc z hz
    exact mem_iUnion₂.mpr ⟨x,hs.mem_toFinset.mpr hx,by rwa [sub_eq_add_neg] at he⟩
  have hvol (x : E) : μ (tile x) = μ K := measure_preimage_add_right μ _ _
  have h := (measure_mono (μ:=μ) cov).trans (measure_biUnion_finset_le hs.toFinset tile)
  rw [addHaar_smul_of_nonneg μ (by norm_num : (0:ℝ) ≤ 3)] at h
  simp only [hvol,Finset.sum_const, nsmul_eq_mul, ← Nat.cast_ofNat (R:=ℝ) (n:=3),
    ← Nat.cast_pow, ENNReal.ofReal_natCast] at h
  rw [ncard_eq_toFinset_card S hs]
  exact Nat.cast_le.mp ((ENNReal.mul_le_mul_iff_left hp.ne' hf.ne).mp h)

namespace Facet
variable (F : Facet E)

/-- Centers on the top layer in coordinates based at c + a/2. -/
def layer (S : Set E) (c : E) : Set F.f.ker :=
  {v | c + (1/2:ℝ) • F.a + (v:E) ∈ S}

theorem layer_finite (hs : S.Finite) (c : E) : (F.layer S c).Finite := by
  apply hs.preimage (f:=fun v : F.f.ker => c + (1/2:ℝ) • F.a + (v:E))
  intro u _ v _ h
  exact Subtype.ext (add_left_cancel h)

theorem twice_mem (C : Centered S c) {v : F.f.ker} (hv : v ∈ F.layer S c) :
    (2:ℝ) • v ∈ sectionAt F.f F.a := by
  have h := C.small (c + (1/2:ℝ) • F.a + (v:E)) hv
  change ‖F.a + (2:ℝ) • (v:E)‖ ≤ 1
  rwa [show F.a + (2:ℝ) • (v:E) =
    (2:ℝ) • (c + (1/2:ℝ) • F.a + (v:E) - c) by module]

theorem layer_cover (C : Centered S c) (v : F.f.ker) (hv : v ∈ sectionAt F.f F.a) :
    ∃ u ∈ F.layer S c, (3:ℝ) • v - (4:ℝ) • u ∈ sectionAt F.f F.a := by
  obtain ⟨x,hx,hu⟩ := C.triple (F.a + (v:E)) hv
  have he : F.f (x-c) = 1/2 := by
    have h1 := F.bound _ hu
    have h2 := F.bound _ (C.small x hx)
    simp only [map_add,map_smul,map_sub,smul_eq_mul,F.top,LinearMap.mem_ker.mp v.property] at h1 h2
    rw [map_sub]
    linarith
  let u : F.f.ker := ⟨x-c-(1/2:ℝ) • F.a, by
    rw [LinearMap.mem_ker,map_sub,he,map_smul,F.top,smul_eq_mul,mul_one,sub_self]⟩
  refine ⟨u,?_,?_⟩
  · change c + (1/2:ℝ) • F.a + (x-c-(1/2:ℝ) • F.a) ∈ S
    rwa [show c + (1/2:ℝ) • F.a + (x-c-(1/2:ℝ) • F.a) = x by module]
  · change ‖F.a + ((3:ℝ) • (v:E) - (4:ℝ) • (x-c-(1/2:ℝ) • F.a))‖ ≤ 1
    rwa [show F.a + ((3:ℝ) • (v:E) - (4:ℝ) • (x-c-(1/2:ℝ) • F.a)) =
      (3:ℝ) • (F.a + (v:E)) - (4:ℝ) • (x-c) by module]

theorem layer_packed [FiniteDimensional ℝ E] (P : Packed S) (C : Centered S c) :
    Packed (F.layer S c) := by
  have hfin := F.layer_finite P.finite c
  have hsub : sectionAt F.f F.a ⊆ closedBall (0 : F.f.ker) 2 := by
    intro v hv
    rw [mem_closedBall,dist_zero_right,← Submodule.norm_coe]
    change ‖F.a + (v:E)‖ ≤ 1 at hv
    have h := norm_sub_le (F.a + (v:E)) F.a
    rw [add_sub_cancel_left] at h
    linarith [F.unit]
  apply packed_of_large _ hfin _ _ (cover_count F.full hsub hfin (F.layer_cover C))
  · intro u hu v hv
    have h := P.diam (c + (1/2:ℝ) • F.a + (u:E)) hu (c + (1/2:ℝ) • F.a + (v:E)) hv
    rw [add_sub_add_left_eq_sub] at h
    exact h
  · intro u hu v hv hn
    have h := P.sep (c + (1/2:ℝ) • F.a + (u:E)) hu (c + (1/2:ℝ) • F.a + (v:E)) hv
      (fun e => hn (Subtype.ext (add_left_cancel e)))
    rw [add_sub_add_left_eq_sub] at h
    exact h

/-- A facet contains a translate of the entire central section. -/
theorem contains_section [FiniteDimensional ℝ E] (P : Packed S) (C : Centered S c) :
    ∃ e : E, F.f e = 1 ∧ ∀ v : F.f.ker, ‖v‖ ≤ 1 → ‖e + (v:E)‖ ≤ 1 := by
  obtain ⟨b,_,hb⟩ := (F.layer_packed P C).central
  let L := (2:ℝ) • (LinearMap.id : F.f.ker →ₗ[ℝ] F.f.ker)
  have hs : F.layer S c ⊆ L ⁻¹' sectionAt F.f F.a := fun _ hv => F.twice_mem C hv
  have hh := convexHull_min hs ((convex_sectionAt F.f F.a).linear_preimage L)
  refine ⟨F.a + (2:ℝ) • (b:E),?_,fun v hv => ?_⟩
  · simp [F.top,LinearMap.mem_ker.mp b.property]
  · have h := hh (hb v hv)
    change ‖F.a + (2:ℝ) • ((b:E) + (1/2:ℝ) • (v:E))‖ ≤ 1 at h
    rwa [show F.a + (2:ℝ) • (b:E) + (v:E) =
      F.a + (2:ℝ) • ((b:E) + (1/2:ℝ) • (v:E)) by module]

end Facet
end TwoDistances
