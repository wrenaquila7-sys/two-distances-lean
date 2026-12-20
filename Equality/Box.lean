module

public import Equality.Layer
public import Mathlib.Analysis.Normed.Module.HahnBanach

/-! Split off a maximum-norm coordinate, then induct on the dimension. -/

open Set Metric

@[expose] public section

namespace TwoDistances
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The linear identification given by a transverse vector and the kernel. -/
noncomputable def splitEquiv (f : E →ₗ[ℝ] ℝ) (e : E) (he : f e = 1) :
    (ℝ × f.ker) ≃ₗ[ℝ] E where
  toFun p := p.1 • e + (p.2:E)
  map_add' p q := by
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,add_smul]
    abel
  map_smul' t p := by
    simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul,smul_eq_mul,
      RingHom.id_apply,smul_add,smul_smul]
  invFun x := (f x,kerProj f e he x)
  left_inv p := by
    have h : f (p.1 • e + (p.2:E)) = p.1 := by
      rw [map_add,map_smul,he,LinearMap.mem_ker.mp p.2.property,smul_eq_mul,mul_one,add_zero]
    apply Prod.ext h
    apply Subtype.ext
    change (kerProj f e he (p.1 • e + (p.2:E)) : E) = (p.2:E)
    rw [kerProj_apply,h,add_sub_cancel_left]
  right_inv x := by
    change f x • e + (kerProj f e he x : E) = x
    rw [kerProj_apply,add_sub_cancel]

/-- If the upper face contains a copy of the central section, the whole
ball is a prism. A norming functional for a horizontal vector kills e. -/
theorem Facet.prism (F : Facet E) {e : E} (he : F.f e = 1)
    (hcap : ∀ v : F.f.ker, ‖v‖ ≤ 1 → ‖e + (v:E)‖ ≤ 1)
    (t : ℝ) (v : F.f.ker) :
    ‖t • e + (v:E)‖ ≤ 1 ↔ |t| ≤ 1 ∧ ‖v‖ ≤ 1 := by
  constructor
  · intro hx
    constructor
    · have hh := F.bound _ hx
      have hh' := F.bound (-(t • e + (v:E))) (by rwa [norm_neg])
      simp only [map_neg,map_add,map_smul,he,smul_eq_mul,mul_one,
        LinearMap.mem_ker.mp v.property,add_zero] at hh hh'
      exact abs_le.mpr ⟨by linarith,hh⟩
    · by_contra! hn
      have hp : 0 < ‖v‖ := by linarith
      obtain ⟨g,hg,hgv⟩ := exists_dual_vector ℝ (v:E) (by rw [Submodule.norm_coe]; exact hp.ne')
      have hgv' : g (v:E) = ‖v‖ := by simpa using hgv
      have hb (x : E) (h : ‖x‖ ≤ 1) : -1 ≤ g x ∧ g x ≤ 1 := by
        have hl := g.le_opNorm_of_le h
        rwa [hg,one_mul,Real.norm_eq_abs,abs_le] at hl
      let w := ‖v‖⁻¹ • v
      have hw : ‖w‖ ≤ 1 := by
        rw [show w = ‖v‖⁻¹ • v from rfl,norm_smul,Real.norm_of_nonneg (by positivity),
          inv_mul_cancel₀ hp.ne']
      have hgw : g (w:E) = 1 := by
        change g (‖v‖⁻¹ • (v:E)) = 1
        rw [map_smul,smul_eq_mul,hgv',inv_mul_cancel₀ hp.ne']
      have hu := (hb _ (hcap w hw)).2
      have hd := (hb _ (hcap (-w) (by rwa [norm_neg]))).1
      rw [map_add,hgw] at hu
      rw [Submodule.coe_neg,map_add,map_neg,hgw] at hd
      have hge : g e = 0 := by linarith
      have h := (hb _ hx).2
      rw [map_add,map_smul,smul_eq_mul,hge,hgv',mul_zero,zero_add] at h
      exact hn.not_ge h
  · rintro ⟨ht,hv⟩
    obtain ⟨ht1,ht2⟩ := abs_le.mp ht
    have h1 := hcap v hv
    have h2 := hcap (-v) (by rwa [norm_neg])
    rw [Submodule.coe_neg] at h2
    rw [show t • e + (v:E) = ((1+t)/2) • (e + (v:E)) + ((1-t)/2) • (-(e + -(v:E))) by module]
    apply le_trans (norm_add_le _ _)
    rw [norm_smul,norm_smul,norm_neg,Real.norm_of_nonneg (by linarith : 0 ≤ (1+t)/2),
      Real.norm_of_nonneg (by linarith : 0 ≤ (1-t)/2)]
    nlinarith

/-- The unit ball of any saturated packing is an invertible linear image
of the closed cube. The inductive call is made on the top layer. -/
theorem Packed.parallelotope [FiniteDimensional ℝ E] {S : Set E}
    (P : Packed S) {d : ℕ} (hdim : Module.finrank ℝ E = d) :
    ∃ T : (Fin d → ℝ) ≃ₗ[ℝ] E, ∀ u, ‖T u‖ ≤ 1 ↔ ∀ i, |u i| ≤ 1 := by
  induction d generalizing E with
  | zero =>
    let _ := Module.finrank_zero_iff.mp hdim
    refine ⟨LinearEquiv.ofSubsingleton _ _, fun u => ?_⟩
    simp [Subsingleton.elim u 0]
  | succ n ih =>
    let _ : Nontrivial E := Module.finrank_pos_iff.mp (by rw [hdim]; omega)
    obtain ⟨F⟩ := P.facet
    obtain ⟨c,C⟩ := P.centered
    obtain ⟨e,he,hcap⟩ := F.contains_section P C
    have hdim' : Module.finrank ℝ F.f.ker = n := by have := F.dim; omega
    obtain ⟨T,hT⟩ := ih (F.layer_packed P C) hdim'
    let L := (Fin.consLinearEquiv ℝ (fun _ : Fin (n+1) => ℝ)).symm
    let R := (LinearEquiv.refl ℝ ℝ).prodCongr T
    refine ⟨(L.trans R).trans (splitEquiv F.f e he),fun u => ?_⟩
    change ‖u 0 • e + (T (fun i => u i.succ) : E)‖ ≤ 1 ↔ _
    rw [F.prism he hcap,hT,Fin.forall_fin_succ]

/-- A linear map taking the cube onto the ball is a max-norm isometry. -/
theorem norm_of_cube {d : ℕ} (T : (Fin d → ℝ) ≃ₗ[ℝ] E)
    (hT : ∀ u, ‖T u‖ ≤ 1 ↔ ∀ i, |u i| ≤ 1) (u : Fin d → ℝ) :
    ‖T u‖ = ‖u‖ := by
  have h (v : Fin d → ℝ) : ‖T v‖ ≤ 1 ↔ ‖v‖ ≤ 1 := by
    rw [hT,pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)]
    simp only [Real.norm_eq_abs]
  by_cases hu : u = 0
  · simp [hu]
  have aux (r : ℝ) (hr : 0 < r) : ‖T u‖ ≤ r ↔ ‖u‖ ≤ r := by
    have ht := h (r⁻¹ • u)
    rwa [map_smul,norm_smul,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,
      inv_mul_le_iff₀ hr, inv_mul_le_iff₀ hr, mul_one] at ht
  exact le_antisymm ((aux _ (norm_pos_iff.mpr hu)).mpr le_rfl)
    ((aux _ (norm_pos_iff.mpr (by simpa using hu : T u ≠ 0))).mp le_rfl)

end TwoDistances
