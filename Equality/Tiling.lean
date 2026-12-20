module

public import Equality.Statement
public import Mathlib.Analysis.Convex.Gauge

/-! The paper's tiling lemma, also for a tile with no assumed symmetry.

The norm with unit ball K-K turns the half-translation vectors into a
saturated packing. Its hull contains a translate of half the difference
body by Packed.central. The diameter bound makes this all of K. -/

open Set Metric Topology
open scoped Pointwise

@[expose] public section

namespace TwoDistances

private theorem shape_of_packing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K S : Set E} (hK : Convex ℝ K) (hs : S ⊆ K)
    (hd : ∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ ≤ 1) (P : Packed S) :
    ∃ (c : E) (T : (Fin (Module.finrank ℝ E) → ℝ) ≃ₗ[ℝ] E),
      K = (fun x => c + T x) '' cube (Module.finrank ℝ E) := by
  obtain ⟨c,_,hc⟩ := P.central
  have hin (z : E) (hz : ‖z‖ ≤ 1) : c + (1/2:ℝ) • z ∈ K :=
    convexHull_min hs hK (hc z hz)
  have hout (x : E) (hx : x ∈ K) : ‖(2:ℝ) • (x-c)‖ ≤ 1 := by
    by_contra! hn
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at hn
    have hp : 0 < ‖x-c‖ := by linarith
    have hu : ‖-(‖x-c‖⁻¹ • (x-c))‖ ≤ 1 := by
      rw [norm_neg,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
    have h := hd x hx _ (hin _ hu)
    rw [show x - (c + (1/2:ℝ) • -(‖x-c‖⁻¹ • (x-c))) =
      (1 + (1/2:ℝ) * ‖x-c‖⁻¹) • (x-c) by module, norm_smul,
      Real.norm_of_nonneg (by positivity), add_mul, mul_assoc, inv_mul_cancel₀ hp.ne'] at h
    linarith
  obtain ⟨T,hT⟩ := P.parallelotope rfl
  refine ⟨c,T.trans (LinearEquiv.smulOfNeZero ℝ E (1/2) (by norm_num)),?_⟩
  ext x
  constructor
  · intro hx
    refine ⟨T.symm ((2:ℝ) • (x-c)),(hT _).mp (by rw [T.apply_symm_apply]; exact hout x hx),?_⟩
    change c + (1/2:ℝ) • T (T.symm ((2:ℝ) • (x-c))) = x
    rw [T.apply_symm_apply]
    module
  · rintro ⟨u,hu,rfl⟩
    exact hin _ ((hT u).mpr hu)

private theorem change_norm {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (N : AddGroupNorm E) (hmul : ∀ t : ℝ, ∀ z, N (t • z) = ‖t‖ * N z)
    {K S : Set E} (hK : Convex ℝ K) (hs : S ⊆ K) (hf : S.Finite)
    (hc : 3 ^ Module.finrank ℝ E ≤ S.ncard)
    (hd : ∀ x ∈ K, ∀ y ∈ K, N (x-y) ≤ 1)
    (hp : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1/2 ≤ N (x-y)) :
    ∃ (c : E) (T : (Fin (Module.finrank ℝ E) → ℝ) ≃ₗ[ℝ] E),
      K = (fun x => c + T x) '' cube (Module.finrank ℝ E) := by
  let _ := N.toNormedAddCommGroup
  let _ : NormedSpace ℝ E := { norm_smul_le := fun a z => (hmul a z).le }
  exact shape_of_packing hK hs hd (packed_of_large S hf
    (fun x hx y hy => hd x (hs hx) y (hs hy)) hp hc)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K D : Set E}

private theorem half_mem (hK : Convex ℝ K) (hk : IsCompact K) (hn : K.Nonempty)
    {d : E} (h : ∀ x ∈ K, d + x ∈ (3:ℝ) • K) : (1/2:ℝ) • d ∈ K := by
  by_contra hv
  obtain ⟨f,b,hb,he⟩ := geometric_hahn_banach_closed_point hK hk.isClosed hv
  obtain ⟨x,hx,hmax⟩ := hk.exists_isMaxOn hn f.continuous.continuousOn
  obtain ⟨y,hy,heq⟩ := mem_smul_set.mp (h x hx)
  have hh := congrArg f heq
  simp only [map_add,map_smul,smul_eq_mul] at hh he
  linarith [hb x hx,show f y ≤ f x from hmax hy]

/-- If finitely many translates of a compact convex body tile its triple,
the body is a parallelotope. The disjointness condition translates the open
interiors of the tile. Translation is a homeomorphism. -/
theorem tiling_lemma [FiniteDimensional ℝ E] (hK : Convex ℝ K) (hk : IsCompact K)
    (hi : (interior K).Nonempty) (hf : D.Finite) (ht : D + K = (3:ℝ) • K)
    (hd : ∀ x ∈ D, ∀ y ∈ D, x ≠ y →
      Disjoint ((fun z => x+z) '' interior K) ((fun z => y+z) '' interior K)) :
    ∃ (c : E) (T : (Fin (Module.finrank ℝ E) → ℝ) ≃ₗ[ℝ] E),
      K = (fun x => c + T x) '' cube (Module.finrank ℝ E) := by
  let S := (fun x : E => (1/2:ℝ) • x) '' D
  have hs : S ⊆ K := by
    rintro _ ⟨d,hx,rfl⟩
    apply half_mem hK hk (hi.mono interior_subset)
    exact fun x hy => ht ▸ add_mem_add hx hy
  have hfin : S.Finite := hf.image _
  have hc : 3 ^ Module.finrank ℝ E ≤ S.ncard := by
    obtain ⟨R,hR⟩ := hk.isBounded.subset_closedBall (0:E)
    let U := (fun x : E => (1/2:ℝ) • x) '' S
    refine le_trans (b:=U.ncard) (cover_count hi hR (hfin.image _) ?_) (ncard_image_le hfin)
    intro z hz
    have hv : (3:ℝ) • z ∈ D+K := by rw [ht]; exact smul_mem_smul_set hz
    obtain ⟨x,hx,y,hy,he⟩ := mem_add.mp hv
    refine ⟨_,mem_image_of_mem _ (mem_image_of_mem _ hx),?_⟩
    rw [← he]
    convert hy using 1
    module
  obtain ⟨p,hp⟩ := hi
  have hB : K-K ∈ 𝓝 (0:E) := by
    have hh : (fun x : E => x+p) ⁻¹' K ∈ 𝓝 (0:E) :=
      (continuousAt_id.add continuousAt_const).preimage_mem_nhds
        (mem_interior_iff_mem_nhds.mp (by simpa using hp))
    refine Filter.mem_of_superset hh fun x hx => ?_
    exact mem_sub.mpr ⟨x+p,hx,p,interior_subset hp,add_sub_cancel_right _ _⟩
  have ha : Absorbent ℝ (K-K) := absorbent_nhds_zero hB
  have hsym : ∀ x ∈ K-K, -x ∈ K-K := by
    intro x hx
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp hx
    rw [neg_sub]
    exact sub_mem_sub hv hu
  have hb : Balanced ℝ (K-K) := (balanced_iff_neg_mem (hK.sub hK)).mpr (fun {_} => hsym _)
  have hbb : IsCompact (K-K) := by rw [sub_eq_add_neg]; exact hk.add hk.neg
  let N : AddGroupNorm E := {
    toFun := gauge (K-K)
    map_zero' := gauge_zero
    neg' := gauge_neg hsym
    add_le' := gauge_add_le (hK.sub hK) ha
    eq_zero_of_map_eq_zero' := fun _ => (gauge_eq_zero ha (hbb.isVonNBounded ℝ)).mp }
  refine change_norm N (gauge_smul hb) hK hs hfin hc
    (fun _ hx _ hy => gauge_le_one_of_mem (sub_mem_sub hx hy)) ?_
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hn
  by_contra! h
  change gauge (K-K) ((1/2:ℝ) • x - (1/2:ℝ) • y) < 1/2 at h
  rw [← smul_sub,gauge_smul hb,Real.norm_of_nonneg (by norm_num)] at h
  obtain ⟨r,hr,hr',hxy⟩ := exists_lt_of_gauge_lt ha
    (show gauge (K-K) (x-y) < 1 by linarith)
  obtain ⟨_,hsub,he⟩ := mem_smul_set.mp hxy
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp hsub
  have hi' (w : E) (hw : w ∈ K) : (1-r) • p + r • w ∈ interior K :=
    hK.combo_interior_self_mem_interior hp hw (by linarith) hr.le (by ring)
  apply disjoint_left.mp (hd x hx y hy (fun e => hn (by rw [e])))
    (mem_image_of_mem _ (hi' v hv))
  exact ⟨_,hi' u hu,by
    rw [smul_sub] at he
    exact sub_eq_zero.mp (by
      calc
        _ = (r • u - r • v) - (x-y) := by module
        _ = 0 := sub_eq_zero.mpr he)⟩

end TwoDistances
