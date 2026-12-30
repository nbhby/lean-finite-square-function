/- Copyright 2026 Bo Zhou. Licensed under Apache-2.0. -/
module
public import SquareFunction.Mean
@[expose] public section
noncomputable section
open Set MeasureTheory Real
namespace SquareFunction.Bound
open _root_.SquareFunction.Path _root_.SquareFunction.Mean
variable {X:Type*} [MeasurableSpace X] {μ:Measure X}
def squareConstant (u K:ℝ):ℝ:=(max 1 (C u*(1+K^((u-1)/u))))^(1/min (1/u) ((u-1)/u))
theorem square_function (u:ℝ) (hu:1<u) (D M:ℕ→X→ℝ) (R:X→ℝ) (n:ℕ)
    (hR:∀x,0≤R x) (hD:∀x j,j<n→D j x=M (j+1) x-M j x)
    (hM:∀x j,j≤n→|M j x|≤R x)
    (hDm:∀j,Measurable (D j)) (hMm:Measurable (M n)) (hRm:Measurable R)
    (hq:Integrable (fun x=>q D n x^u) μ)
    (hI1:∀j<n,Integrable (fun x=>D j x^2*(q D j x)^(u-1)) μ)
    (hI2:∀j<n,Integrable (fun x=>(M (j+1) x^2-M j x^2)*(q D j x)^(u-1)) μ)
    (hI3:∀j<n,Integrable (fun x=>(D j x^2)^u) μ)
    (hId:∀j<n,(∫x,D j x^2*(q D j x)^(u-1) ∂μ)=
      ∫x,(M (j+1) x^2-M j x^2)*(q D j x)^(u-1) ∂μ)
    (hI4:Integrable (fun x=>M n x^2*(q D n x)^(u-1)) μ)
    (hI5:Integrable (fun x=>(2*R x)^(2*u-2)*q D n x) μ)
    (F K:ℝ) (hF:0≤F) (hK:0≤K)
    (hMI:Integrable (fun x=>(M n x^2)^u) μ)
    (hRI:Integrable (fun x=>((2*R x)^2)^u) μ)
    (hEnd:(∫x,(M n x^2)^u ∂μ)≤F)
    (hMax:(∫x,((2*R x)^2)^u ∂μ)≤K*F):
  (∫x,q D n x^u ∂μ)≤squareConstant u K * F := by
  let V:=fun x=>q D n x
  let A:=fun x=>M n x^2
  let B:=fun x=>(2*R x)^2
  let H:=∫x,V x^u ∂μ
  have hV:∀x,0≤V x:=fun x=>Q_nonneg _ _
  have hVm:Measurable V := by unfold V q Q;exact Finset.measurable_sum _ fun j _=>(hDm j).pow_const _
  have hAm:Measurable A:=hMm.pow_const _
  have hBm:Measurable B:=(measurable_const.mul hRm).pow_const _
  have hAn:∀x,0≤A x:=fun _=>sq_nonneg _
  have hBn:∀x,0≤B x:=fun _=>sq_nonneg _
  have hH:0≤H:=integral_nonneg fun x=>Real.rpow_nonneg (hV x) _
  have ha:0<1/u:=by positivity
  have hb:0<(u-1)/u:=div_pos (by linarith) (by linarith)
  have hab:1/u+(u-1)/u=1:=by field_simp <;> ring
  have hC:0≤C u:=by unfold C;positivity
  have hfirst:=weighted_first_holder u hu A V hAm hVm hAn hV hMI hq hI4
  have he(x:X):V x*(B x)^(u-1)=(2*R x)^(2*u-2)*q D n x:=by
    unfold B V
    rw [←Real.rpow_natCast,←Real.rpow_mul (mul_nonneg (by norm_num) (hR x))]
    norm_num only [Nat.cast_ofNat]
    rw [show (2:ℝ)*(u-1)=2*u-2 by ring,mul_comm]
  have hI5':Integrable (fun x=>V x*(B x)^(u-1)) μ := by simp_rw [he];exact hI5
  have hsecond:=weighted_first_holder u hu V B hVm hBm hV hBn hq hRI hI5'
  simp_rw [he] at hsecond
  have hf0:0≤∫x,(A x)^u ∂μ:=integral_nonneg fun x=>Real.rpow_nonneg (hAn x) _
  have hb0:0≤∫x,(B x)^u ∂μ:=integral_nonneg fun x=>Real.rpow_nonneg (hBn x) _
  have h1:(∫x,M n x^2*(q D n x)^(u-1) ∂μ)≤F^(1/u)*H^((u-1)/u):=
    hfirst.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hf0 hEnd ha.le) (Real.rpow_nonneg hH _))
  have h2:(∫x,(2*R x)^(2*u-2)*q D n x ∂μ)≤(K*F)^((u-1)/u)*H^(1/u) :=
    hsecond.trans (by rw [mul_comm ((∫ x,V x^u ∂μ)^(1/u))];exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hb0 hMax hb.le) (Real.rpow_nonneg hH _))
  have h:= (expected_path u hu D M R n hR hD hM hq hI1 hI2 hI3 hId hI4 hI5).trans
    (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC)
  exact scalar_square_absorb _ _ (C u) F H K ha hb hab hC hF hH hK h
end SquareFunction.Bound
