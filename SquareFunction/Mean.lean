/- Copyright 2026 Bo Zhou. Licensed under Apache-2.0. -/
module
public import SquareFunction.Path
@[expose] public section
noncomputable section
open Set MeasureTheory Real
open scoped ENNReal
namespace SquareFunction.Mean
open _root_.SquareFunction.Path
variable {X:Type*} [MeasurableSpace X] {μ:Measure X}
theorem real_holder {p q:ℝ} (hpq:p.HolderConjugate q)
  (f g:X→ℝ) (hf:Measurable f) (hg:Measurable g) (hfn:∀x,0≤f x) (hgn:∀x,0≤g x)
  (hfi:Integrable (fun x=>f x^p) μ) (hgi:Integrable (fun x=>g x^q) μ) (hi:Integrable (fun x=>f x*g x) μ):
  (∫x,f x*g x ∂μ)≤(∫x,f x^p ∂μ)^(1/p)*(∫x,g x^q ∂μ)^(1/q) := by
  have H:=ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq (ENNReal.measurable_ofReal.comp hf).aemeasurable
    (ENNReal.measurable_ofReal.comp hg).aemeasurable
  change (∫⁻x,ENNReal.ofReal (f x)*ENNReal.ofReal (g x) ∂μ)≤_ at H
  simp_rw [←ENNReal.ofReal_mul (hfn _)] at H
  rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x=>mul_nonneg (hfn x) (hgn x))] at H
  have heF : (fun x=>ENNReal.ofReal (f x)^p)=(fun x=>ENNReal.ofReal (f x^p)):=funext fun x=>ENNReal.ofReal_rpow_of_nonneg (hfn x) hpq.nonneg
  have heG : (fun x=>ENNReal.ofReal (g x)^q)=(fun x=>ENNReal.ofReal (g x^q)):=funext fun x=>ENNReal.ofReal_rpow_of_nonneg (hgn x) hpq.symm.nonneg
  change _ ≤ (∫⁻x,ENNReal.ofReal (f x)^p ∂μ)^(1/p)*(∫⁻x,ENNReal.ofReal (g x)^q ∂μ)^(1/q) at H
  rw [heF,heG] at H
  rw [←ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ fun x=>Real.rpow_nonneg (hfn x) _),
    ←ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ fun x=>Real.rpow_nonneg (hgn x) _)] at H
  have hfi0:0≤∫x,f x^p ∂μ:=integral_nonneg fun x=>Real.rpow_nonneg (hfn x) _
  have hgi0:0≤∫x,g x^q ∂μ:=integral_nonneg fun x=>Real.rpow_nonneg (hgn x) _
  rw [ENNReal.ofReal_rpow_of_nonneg hfi0 (div_nonneg zero_le_one hpq.nonneg),ENNReal.ofReal_rpow_of_nonneg hgi0 (div_nonneg zero_le_one hpq.symm.nonneg),
    ←ENNReal.ofReal_mul (Real.rpow_nonneg hfi0 _)] at H
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hfi0 _) (Real.rpow_nonneg hgi0 _))).mp H
def q (D:ℕ→X→ℝ) (j:ℕ) (x:X):ℝ := Q (fun k=>D k x) j
theorem expected_path (u:ℝ) (hu:1<u) (D M:ℕ→X→ℝ) (R:X→ℝ) (n:ℕ)
    (hR:∀x,0≤R x) (hD:∀x j,j<n→D j x=M (j+1) x-M j x)
    (hM:∀x j,j≤n→|M j x|≤R x)
    (hq:Integrable (fun x=>q D n x^u) μ)
    (hI1:∀j<n,Integrable (fun x=>D j x^2*(q D j x)^(u-1)) μ)
    (hI2:∀j<n,Integrable (fun x=>(M (j+1) x^2-M j x^2)*(q D j x)^(u-1)) μ)
    (hI3:∀j<n,Integrable (fun x=>(D j x^2)^u) μ)
    (hId:∀j<n,(∫x,D j x^2*(q D j x)^(u-1) ∂μ)=
      ∫x,(M (j+1) x^2-M j x^2)*(q D j x)^(u-1) ∂μ)
    (hI4:Integrable (fun x=>M n x^2*(q D n x)^(u-1)) μ)
    (hI5:Integrable (fun x=>(2*R x)^(2*u-2)*q D n x) μ):
  (∫x,q D n x^u ∂μ)≤C u*((∫x,M n x^2*(q D n x)^(u-1) ∂μ)+(∫x,(2*R x)^(2*u-2)*q D n x ∂μ)) := by
  let a:=fun j x=>D j x^2*(q D j x)^(u-1)
  let b:=fun j x=>(M (j+1) x^2-M j x^2)*(q D j x)^(u-1)
  let c:=fun j x=>(D j x^2)^u
  let S:=Finset.range n
  have hC:0≤C u:=by unfold C;positivity
  have ha(j:ℕ)(hj:j∈S):Integrable (a j) μ := hI1 j (Finset.mem_range.mp hj)
  have hb(j:ℕ)(hj:j∈S):Integrable (b j) μ := hI2 j (Finset.mem_range.mp hj)
  have hc(j:ℕ)(hj:j∈S):Integrable (c j) μ := hI3 j (Finset.mem_range.mp hj)
  have hsumA:Integrable (fun x=>∑j∈S,a j x) μ := integrable_finsetSum _ ha
  have hsumB:Integrable (fun x=>∑j∈S,b j x) μ := integrable_finsetSum _ hb
  have hsumC:Integrable (fun x=>∑j∈S,c j x) μ := integrable_finsetSum _ hc
  have hpoint(x:X):q D n x^u≤C u*((∑j∈S,a j x)+(∑j∈S,c j x)) := by
    rw [←Finset.sum_add_distrib]
    exact square_path u hu (fun j=>D j x) n
  have H:=integral_mono hq ((hsumA.add hsumC).const_mul (C u)) hpoint
  rw [integral_const_mul] at H
  simp only [Pi.add_apply] at H
  rw [integral_add hsumA hsumC,integral_finsetSum _ ha] at H
  have heq : (∑j∈S,∫x,a j x ∂μ)=∑j∈S,∫x,b j x ∂μ:=
    Finset.sum_congr rfl (fun j hj=>hId j (Finset.mem_range.mp hj))
  rw [heq,←integral_finsetSum _ hb] at H
  have h2:=integral_mono hsumB hI4 (fun x=>predictable_summation u hu (fun j=>D j x) (fun j=>M j x) n)
  have h3:=integral_mono hsumC hI5 (fun x=>high_moment_path u hu (fun j=>D j x) (fun j=>M j x) n (R x) (hR x) (hD x) (hM x))
  exact H.trans (mul_le_mul_of_nonneg_left (add_le_add h2 h3) hC)
theorem power_conj (u:ℝ) (hu:1<u) : u.HolderConjugate (u/(u-1)) :=
  (Real.holderConjugate_iff_eq_conjExponent hu).mpr rfl
theorem weighted_first_holder (u:ℝ)(hu:1<u) (A Q:X→ℝ) (hA:Measurable A)(hQ:Measurable Q)
    (hAn:∀x,0≤A x)(hQn:∀x,0≤Q x)
    (hAi:Integrable (fun x=>A x^u) μ)(hQi:Integrable (fun x=>Q x^u) μ)
    (hProd:Integrable (fun x=>A x*(Q x)^(u-1)) μ):
    (∫x,A x*(Q x)^(u-1) ∂μ)≤(∫x,A x^u ∂μ)^(1/u)*(∫x,Q x^u ∂μ)^((u-1)/u) := by
  let v:=u/(u-1)
  have hu1:0<u-1:=by linarith
  have hv:0<v:=by unfold v;positivity
  have hE(x:X):((Q x)^(u-1))^v=(Q x)^u:=by rw [←Real.rpow_mul (hQn x)];congr 1;unfold v;field_simp
  have hgi:Integrable (fun x=>((Q x)^(u-1))^v) μ:=by simp_rw [hE];exact hQi
  have h:=real_holder (power_conj u hu) A (fun x=>(Q x)^(u-1)) hA
    ((Real.continuous_rpow_const hu1.le).measurable.comp hQ) hAn (fun x=>Real.rpow_nonneg (hQn x) _)
    hAi hgi hProd
  have heq : (∫x,((Q x)^(u-1))^(u/(u-1)) ∂μ)=∫x,Q x^u ∂μ := integral_congr_ae (ae_of_all _ hE)
  rw [heq] at h
  convert h using 2; field_simp
theorem scalar_square_absorb (a b C F H K:ℝ) (ha:0<a) (hb:0<b) (hab:a+b=1)
    (hC:0≤C) (hF:0≤F) (hH:0≤H) (hK:0≤K)
    (h:H≤C*(F^a*H^b+(K*F)^b*H^a)):
  H≤(max 1 (C*(1+K^b)))^(1/min a b)*F := by
  let d:=min a b
  let L:=max 1 (C*(1+K^b))
  have hd:0<d:=lt_min ha hb
  have hL:1≤L:=le_max_left _ _
  have hL0:0<L:=zero_lt_one.trans_le hL
  have hp:1≤L^(1/d):=Real.one_le_rpow hL (by positivity)
  by_cases hHF:H≤F
  · exact hHF.trans (le_mul_of_one_le_left hF hp)
  have hH':0<H:=hF.trans_lt (lt_of_not_ge hHF)
  have hF':0<F:=by
    by_contra! hf
    have hf':F=0:=le_antisymm hf hF
    simp [hf',Real.zero_rpow ha.ne',Real.zero_rpow hb.ne'] at h
    linarith
  let q:=F/H
  have hq:0<q:=div_pos hF' hH'
  have hq1:q≤1:=(div_le_iff₀ hH').mpr (by linarith [lt_of_not_ge hHF])
  have hqF: q*H=F:=div_mul_cancel₀ _ hH'.ne'
  have hE1:F^a*H^b=q^a*H:=by
    rw [←hqF,Real.mul_rpow hq.le hH, mul_assoc,←Real.rpow_add hH',hab,Real.rpow_one]
  have hE2:(K*F)^b*H^a=K^b*q^b*H:=by
    rw [←hqF,Real.mul_rpow hK (by positivity),Real.mul_rpow hq.le hH,←mul_assoc, mul_assoc (K^b*q^b),←Real.rpow_add hH',add_comm b a,hab,Real.rpow_one]
  rw [hE1,hE2,←add_mul,←mul_assoc] at h
  have h1:1≤C*(q^a+K^b*q^b):=le_of_mul_le_mul_right (by simpa using h) hH'
  have hqa:q^a≤q^d:=Real.rpow_le_rpow_of_exponent_ge hq hq1 (min_le_left _ _)
  have hqb:q^b≤q^d:=Real.rpow_le_rpow_of_exponent_ge hq hq1 (min_le_right _ _)
  have h2:1≤L*q^d:=by
    calc
      _≤C*(q^a+K^b*q^b):=h1
      _≤C*(q^d+K^b*q^d):=mul_le_mul_of_nonneg_left (add_le_add hqa (mul_le_mul_of_nonneg_left hqb (Real.rpow_nonneg hK _))) hC
      _=C*(1+K^b)*q^d:=by ring
      _≤_:=mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hq.le _)
  have h3: L⁻¹≤q^d := (inv_le_iff_one_le_mul₀ hL0).mpr (by simpa [mul_comm] using h2)
  have h4:=Real.rpow_le_rpow (inv_nonneg.mpr hL0.le) h3 (show 0≤1/d by positivity)
  rw [←Real.rpow_mul hq.le,show d*(1/d)=1 by field_simp,Real.rpow_one,Real.inv_rpow hL0.le] at h4
  have hLpow:0<L^(1/d):=Real.rpow_pos_of_pos hL0 _
  have h5:=mul_le_mul_of_nonneg_right h4 hH
  rw [hqF] at h5
  change (L^(1/d))⁻¹*H≤F at h5
  rw [inv_mul_eq_div] at h5
  exact (div_le_iff₀ hLpow).mp h5 |>.trans_eq (by ring)
end SquareFunction.Mean
