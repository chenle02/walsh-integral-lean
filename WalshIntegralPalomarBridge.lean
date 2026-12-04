module

public import WalshIntegralPalomarDefs
public import WalshIntegral

/-!
# From the Palomar definitions to the library

`WalshIntegralPalomarDefs` is the definition block of `WalshIntegralPalomarChallenge.lean`, byte for
byte. It copies the library's definitions into the namespace `WalshIntegralPalomar` with their
bodies unchanged, so each copy is the library's definition by `rfl`. `IsWhiteNoise` and
`CausalKernel` are copied structures: new types with the library's fields, which convert field by
field. `ExtendsElementary` is new. It says exactly that a map agrees with the library's elementary
integral on every elementary integrand (`extendsElementary_iff`), so by `Integral.walshL2_unique`
the only such map is the library's `walshL2` (`eq_walshL2`). `WalshIntegralPalomarSolution.lean`
proves the Palomar statements from these facts and the library theorems.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace WalshIntegralPalomar.Bridge

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators

/-! ### The copied definitions are the library's -/

theorem timeSpaceVolume_eq : timeSpaceVolume = WalshIntegral.WhiteNoise.timeSpaceVolume := rfl

theorem H_eq : H = WalshIntegral.WhiteNoise.H := rfl

theorem supportedBefore_eq : SupportedBefore = WalshIntegral.WhiteNoise.SupportedBefore := rfl

theorem supportedAfter_eq : SupportedAfter = WalshIntegral.WhiteNoise.SupportedAfter := rfl

theorem productGaussian_eq : productGaussian = WalshIntegral.WhiteNoise.productGaussian := rfl

theorem completedSample_eq : CompletedSample = WalshIntegral.WhiteNoise.CompletedSample := rfl

theorem completedProductGaussian_eq :
    completedProductGaussian = WalshIntegral.WhiteNoise.completedProductGaussian := rfl

section Sample

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

theorem futureSigma_eq (W : H →L[ℝ] Lp ℝ 2 P) (s : ℝ≥0) :
    futureSigma W s = WalshIntegral.WhiteNoise.futureSigma W s := rfl

theorem pastSigma_eq (W : H →L[ℝ] Lp ℝ 2 P) (t : ℝ≥0) :
    pastSigma W t = WalshIntegral.WhiteNoise.pastSigma W t := rfl

theorem isCompletedNatural_iff (F : Filtration ℝ≥0 mΩ) (W : H →L[ℝ] Lp ℝ 2 P) :
    IsCompletedNatural P F W ↔ WalshIntegral.WhiteNoise.IsCompletedNatural P F W := Iff.rfl

/-- `IsWhiteNoise` is a copy of the library's structure, with the same four fields. -/
theorem isWhiteNoise_iff [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (W : H →L[ℝ] Lp ℝ 2 P) :
    IsWhiteNoise P F W ↔ WalshIntegral.WhiteNoise.IsWhiteNoise P F W :=
  ⟨fun h => ⟨h.isometry, h.gaussian, h.adapted, h.future_independent⟩,
    fun h => ⟨h.isometry, h.gaussian, h.adapted, h.future_independent⟩⟩

end Sample

section Space

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem predictableSigma_eq (F : Filtration ℝ≥0 mΩ) :
    predictableSigma F = WalshIntegral.Predictable.predictableSigma F := rfl

theorem spaceTimeSample_eq (P : Measure Ω) :
    spaceTimeSample P = WalshIntegral.Integral.spaceTimeSample P := rfl

theorem predL2Submodule_eq (F : Filtration ℝ≥0 mΩ) (P : Measure Ω) :
    predL2Submodule F P = WalshIntegral.Integral.predL2Submodule F P := rfl

theorem predL2_eq (F : Filtration ℝ≥0 mΩ) (P : Measure Ω) :
    PredL2 F P = WalshIntegral.Integral.PredL2 F P := rfl

theorem mixedNormSq_eq (P : Measure Ω) (p : ℝ) (G : ℝ → ℝ → Ω → ℝ) :
    mixedNormSq P p G = WalshIntegral.MomentBound.mixedNormSq P p G := rfl

/-- `CausalKernel` is a copy of the library's structure: the two types correspond field by field. -/
def causalKernelEquiv : CausalKernel ≃ WalshIntegral.Modification.CausalKernel where
  toFun K := ⟨K.K, K.measurable, K.causal, K.memLp, K.tendsto_sq⟩
  invFun K := ⟨K.K, K.measurable, K.causal, K.memLp, K.tendsto_sq⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit mΩ in
theorem kernelField_eq (K : CausalKernel) (t x : ℝ) (Φ : ℝ → ℝ → Ω → ℝ) :
    kernelField K t x Φ =
      WalshIntegral.Modification.kernelField (causalKernelEquiv K) t x Φ := rfl

theorem kernelVariance_eq (P : Measure Ω) (K : CausalKernel) (Φ : ℝ → ℝ → Ω → ℝ) (t x : ℝ) :
    kernelVariance P K Φ t x =
      WalshIntegral.Modification.kernelVariance P (causalKernelEquiv K) Φ t x := rfl

end Space

/-! ### The elementary integral -/

section Extends

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ}

/-- `ExtendsElementary F W J` says exactly that `J` agrees with the library's elementary integral
on every elementary integrand of the library. -/
theorem extendsElementary_iff (W : H →L[ℝ] Lp ℝ 2 P) (J : PredL2 F P →L[ℝ] Lp ℝ 2 P) :
    ExtendsElementary F W J ↔
      ∀ e : WalshIntegral.Integral.Elementary F,
        J (WalshIntegral.Integral.elementaryClass P e) =
          WalshIntegral.Integral.elementaryIntegral W e := by
  constructor
  · intro hJ e
    apply Lp.ext
    exact (hJ e.s e.t e.A e.coeff
      (WalshIntegral.WhiteNoise.rectangle e.s e.t e.A e.measurableSet_A e.volume_A_ne_top)
      (WalshIntegral.Integral.elementaryClass P e) e.s_lt_t e.measurableSet_A
      e.volume_A_ne_top e.measurable_coeff e.bounded_coeff
      (WalshIntegral.WhiteNoise.rectangle_ae e.s e.t e.A e.measurableSet_A e.volume_A_ne_top)
      (WalshIntegral.Integral.toPredL2_ae e.field e.inDomain)).trans
      (WalshIntegral.Integral.elementaryIntegral_ae W e).symm
  · intro hJ s t A X h g hst hA hAfin hX hXb hh hg
    let e : WalshIntegral.Integral.Elementary F := ⟨s, t, hst, A, hA, hAfin, X, hX, hXb⟩
    have hrect : h = WalshIntegral.WhiteNoise.rectangle s t A hA hAfin :=
      Lp.ext (hh.trans (WalshIntegral.WhiteNoise.rectangle_ae s t A hA hAfin).symm)
    have hclass : g = WalshIntegral.Integral.elementaryClass P e :=
      Subtype.ext (Lp.ext (hg.trans
        (WalshIntegral.Integral.toPredL2_ae e.field e.inDomain).symm))
    rw [hclass, hrect, hJ e]
    exact WalshIntegral.Integral.elementaryIntegral_ae W e

/-- The library's Walsh integral agrees with the elementary integral. -/
theorem extendsElementary_walshL2 {W : H →L[ℝ] Lp ℝ 2 P} (hW : IsWhiteNoise P F W) :
    ExtendsElementary F W
      (WalshIntegral.Integral.walshL2 ((isWhiteNoise_iff F W).mp hW)).toContinuousLinearMap :=
  (extendsElementary_iff W _).mpr
    (WalshIntegral.Integral.walshL2_elementary ((isWhiteNoise_iff F W).mp hW))

/-- Every map that agrees with the elementary integral is the library's Walsh integral. -/
theorem eq_walshL2 {W : H →L[ℝ] Lp ℝ 2 P} (hW : IsWhiteNoise P F W)
    {J : PredL2 F P →L[ℝ] Lp ℝ 2 P} (hJ : ExtendsElementary F W J) :
    J = (WalshIntegral.Integral.walshL2 ((isWhiteNoise_iff F W).mp hW)).toContinuousLinearMap :=
  WalshIntegral.Integral.walshL2_unique ((isWhiteNoise_iff F W).mp hW) J
    ((extendsElementary_iff W J).mp hJ)

end Extends

end WalshIntegralPalomar.Bridge
