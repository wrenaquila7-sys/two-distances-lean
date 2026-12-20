module

public import Equality.Projected

/-! The equality case of Brunn–Minkowski for a body and its negative.
The proof uses inverse levels of d-th roots of cap volumes, so there is
no regularity requirement on the boundary of the convex body. -/

open Set MeasureTheory Measure
open scoped Pointwise ENNReal

@[expose] public section

namespace TwoDistances
namespace BM
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {K J : Set E}

/-- Equality at equal volume identifies the supports after translating
by the centroid difference. -/
theorem translated_subset (hk : Body K) (hj : Body J)
    (he : μ.real K = μ.real J)
    (hadd : μ.real (K+J) = 2 ^ Module.finrank ℝ E * μ.real K) :
    ∀ x ∈ J, center μ K - center μ J + x ∈ K := by
  intro x hx
  by_contra hn
  obtain ⟨f,t,ht,ht'⟩ :=
    geometric_hahn_banach_closed_point hk.convex hk.compact.isClosed hn
  have hf : f ≠ 0 := by
    obtain ⟨z,hz⟩ := hk.nonempty
    rintro rfl
    exact (ht _ hz).not_ge ht'.le
  let R := rootVol μ K
  have hR : R ∈ Icc 0 R := ⟨root_nonneg μ K,le_rfl⟩
  have hr : rootVol μ J = R := (root_eq μ).mpr he.symm
  obtain ⟨a,ha⟩ := inverse_exists hk hf (show rootVol μ K = R from rfl)
  obtain ⟨b,hb⟩ := inverse_exists hj hf hr
  have hsh := ha.shift hb hk hj rfl he hadd hf
  have hc := projected_centers hk hj he (ha.projections hb hk hj rfl hr hsh)
  obtain ⟨y,hy,hy'⟩ := (ha _ hR).1
  have hbnd := hb.maximal hj hr x hx
  rw [map_add,map_sub] at ht'
  linarith [ht y hy,hsh R hR]

end BM

/-- Brunn–Minkowski equality as used in the paper. A full-dimensional
compact convex set whose difference body has the minimal possible volume
is centrally symmetric. The measure may be any additive Haar measure. -/
theorem brunn_minkowski_equality {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {K : Set E}
    (hk : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (he : μ (K-K) = 2 ^ Module.finrank ℝ E * μ K) :
    ∃ c : E, ∀ x : E, x ∈ K ↔ (2:ℝ) • c - x ∈ K := by
  rcases subsingleton_or_nontrivial E with h|h
  · exact ⟨0,fun x => by rw [Subsingleton.elim ((2:ℝ) • (0:E) - x) x]⟩
  have H : BM.Body K := ⟨hk,hc,hi⟩
  have hneg : μ.real K = μ.real (-K) := by rw [Measure.real,Measure.real,measure_neg]
  have hv : μ.real (K + -K) = 2 ^ Module.finrank ℝ E * μ.real K := by
    rw [← sub_eq_add_neg,Measure.real,he,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofNat]
    rfl
  let w := BM.center μ K - BM.center μ (-K)
  have hs (x : E) (hx : x ∈ K) : w-x ∈ K := by
    rw [sub_eq_add_neg]
    exact BM.translated_subset H H.neg hneg hv (-x) (by simpa)
  refine ⟨(1/2:ℝ) • w,fun x => ?_⟩
  rw [smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul]
  exact ⟨hs x,fun h' => by simpa using hs (w-x) h'⟩

end TwoDistances
