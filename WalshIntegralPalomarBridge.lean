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
the only such map is the library's `walshL2` (`eq_walshL2`). The last section proves each
Palomar statement, stated as in the Challenge, and `WalshIntegralPalomarSolution.lean`
applies each of those lemmas in one line.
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

/-! ### Proofs of the Palomar statements

Each statement below is the Challenge's, word for word. Each is proved from the library
theorem that its Challenge docstring names. `WalshIntegralPalomarSolution.lean` applies
each lemma in one line. -/

section Statements

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators

/-- Proof of `WalshIntegralPalomar.exists_completed_whiteNoise`, stated as in the Challenge. -/
theorem exists_completed_whiteNoise :
    ∃ (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace CompletedSample))
      (W : H →L[ℝ] Lp ℝ 2 completedProductGaussian)
      (e : HilbertBasis ℕ ℝ H) (ξ : ℕ → Lp ℝ 2 completedProductGaussian),
      IsWhiteNoise completedProductGaussian F W ∧
      IsCompletedNatural completedProductGaussian F W ∧
      (∀ n, (fun ω => ξ n ω) =ᵐ[completedProductGaussian] (fun ω => ω n)) ∧
      ∀ h : H, Tendsto (fun N => ∑ n ∈ Finset.range N, (inner ℝ h (e n)) • ξ n)
        atTop (𝓝 (W h)) := by
  obtain ⟨F, W, e, ξ, hW, hN, hξ, hT⟩ := WalshIntegral.WhiteNoise.exists_completed_whiteNoise
  exact ⟨F, W, e, ξ, (isWhiteNoise_iff F W).mpr hW, hN, hξ, hT⟩

section Adapted

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Proof of `WalshIntegralPalomar.measurable_timeSection`, stated as in the Challenge. -/
theorem measurable_timeSection (F : Filtration ℝ≥0 mΩ)
    {f : ℝ × ℝ × Ω → ℝ} (hf : Measurable[predictableSigma F] f)
    (t : ℝ≥0) (x : ℝ) :
    Measurable[F t] (fun ω => f ((t : ℝ), x, ω)) := by
  exact WalshIntegral.Predictable.measurable_timeSection F hf t x

end Adapted

/-- Proof of `WalshIntegralPalomar.eLpNorm_sum_sq_le`, stated as in the Challenge. -/
theorem eLpNorm_sum_sq_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    {p : ℝ} (hp : 2 ≤ p) (d : ℕ → Ω → ℝ)
    (hadapted : ∀ k, StronglyMeasurable[ℱ (k + 1)] (d k))
    (hLp : ∀ k, MemLp (d k) (ENNReal.ofReal p) P)
    (hcentered : ∀ k, P[d k | ℱ k] =ᵐ[P] (0 : Ω → ℝ)) (n : ℕ) :
    eLpNorm (fun ω => ∑ k ∈ Finset.range n, d k ω) (ENNReal.ofReal p) P ^ 2 ≤
      ENNReal.ofReal (p - 1) *
        ∑ k ∈ Finset.range n, eLpNorm (d k) (ENNReal.ofReal p) P ^ 2 := by
  exact WalshIntegral.Rio.eLpNorm_sum_sq_le P ℱ hp d hadapted hLp hcentered n

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {W : H →L[ℝ] Lp ℝ 2 P}

/-- Proof of `WalshIntegralPalomar.existsUnique_extendsElementary`, stated as in the Challenge. -/
theorem existsUnique_extendsElementary (hW : IsWhiteNoise P F W) :
    ∃! J : PredL2 F P →L[ℝ] Lp ℝ 2 P, ExtendsElementary F W J := by
  exact ⟨_, extendsElementary_walshL2 hW, fun J hJ => eq_walshL2 hW hJ⟩

/-- Proof of `WalshIntegralPalomar.integral_sq_eq`, stated as in the Challenge. -/
theorem integral_sq_eq (hW : IsWhiteNoise P F W) {J : PredL2 F P →L[ℝ] Lp ℝ 2 P}
    (hJ : ExtendsElementary F W J) (G : PredL2 F P) :
    (∫ ω, (J G ω) ^ 2 ∂P) = ∫ q : ℝ × ℝ × Ω, (G.val q) ^ 2 ∂spaceTimeSample P := by
  rw [eq_walshL2 hW hJ]
  exact WalshIntegral.Integral.integral_sq_walshL2 _ G

/-- Proof of `WalshIntegralPalomar.integral_eq_zero`, stated as in the Challenge. -/
theorem integral_eq_zero (hW : IsWhiteNoise P F W) {J : PredL2 F P →L[ℝ] Lp ℝ 2 P}
    (hJ : ExtendsElementary F W J) (G : PredL2 F P) :
    ∫ ω, J G ω ∂P = 0 := by
  rw [eq_walshL2 hW hJ]
  exact WalshIntegral.Integral.integral_walshL2 _ G

/-- Proof of `WalshIntegralPalomar.exists_predL2_of_mixedNormSq_lt_top`, stated as in the
Challenge. -/
theorem exists_predL2_of_mixedNormSq_lt_top {p : ℝ} (hp : 2 ≤ p) (G : ℝ → ℝ → Ω → ℝ)
    (hG : Measurable[predictableSigma F] (fun q : ℝ × ℝ × Ω => G q.1 q.2.1 q.2.2))
    (hfin : mixedNormSq P p G < ⊤) :
    ∃ g : PredL2 F P, (fun q => (g : Lp ℝ 2 (spaceTimeSample P)) q) =ᵐ[spaceTimeSample P]
      fun q : ℝ × ℝ × Ω => G q.1 q.2.1 q.2.2 := by
  have hd := WalshIntegral.MomentBound.inDomain_of_mixedNormSq_lt_top (F := F) (P := P) hp hG hfin
  exact ⟨WalshIntegral.Integral.toPredL2 G hd, WalshIntegral.Integral.toPredL2_ae G hd⟩

/-- Proof of `WalshIntegralPalomar.eLpNorm_sq_le`, stated as in the Challenge. -/
theorem eLpNorm_sq_le (hW : IsWhiteNoise P F W) {J : PredL2 F P →L[ℝ] Lp ℝ 2 P}
    (hJ : ExtendsElementary F W J) {p : ℝ} (hp : 2 ≤ p) (G : ℝ → ℝ → Ω → ℝ)
    (hG : Measurable[predictableSigma F] (fun q : ℝ × ℝ × Ω => G q.1 q.2.1 q.2.2))
    (hfin : mixedNormSq P p G < ⊤) (g : PredL2 F P)
    (hg : (fun q => (g : Lp ℝ 2 (spaceTimeSample P)) q) =ᵐ[spaceTimeSample P]
      fun q : ℝ × ℝ × Ω => G q.1 q.2.1 q.2.2) :
    eLpNorm (fun ω => J g ω) (ENNReal.ofReal p) P ^ 2 ≤
      ENNReal.ofReal (p - 1) * mixedNormSq P p G := by
  have hW' := (isWhiteNoise_iff F W).mp hW
  have hd := WalshIntegral.MomentBound.inDomain_of_mixedNormSq_lt_top (F := F) (P := P) hp hG hfin
  have hclass : g = WalshIntegral.Integral.toPredL2 G hd :=
    Subtype.ext (Lp.ext (hg.trans (WalshIntegral.Integral.toPredL2_ae G hd).symm))
  have hJg : (fun ω => J g ω) =ᵐ[P] WalshIntegral.Integral.walshT hW' G := by
    rw [eq_walshL2 hW hJ, hclass]
    exact (WalshIntegral.Integral.walshT_ae_eq hW' G hd).symm
  rw [eLpNorm_congr_ae hJg]
  exact WalshIntegral.MomentBound.eLpNorm_walshT_sq_le hW' hp G hG hfin

/-- Proof of `WalshIntegralPalomar.exists_predictable_modification`, stated as in the Challenge. -/
theorem exists_predictable_modification (hW : IsWhiteNoise P F W)
    {J : PredL2 F P →L[ℝ] Lp ℝ 2 P} (hJ : ExtendsElementary F W J) (K : CausalKernel)
    (Φ : ℝ → ℝ → Ω → ℝ)
    (hΦ : Measurable[predictableSigma F] (fun q : ℝ × ℝ × Ω => Φ q.1 q.2.1 q.2.2))
    (hfin : ∀ t x, kernelVariance P K Φ t x < ⊤) :
    ∃ Ψ : ℝ → ℝ → Ω → ℝ,
      Measurable[predictableSigma F] (fun q : ℝ × ℝ × Ω => Ψ q.1 q.2.1 q.2.2) ∧
      ∀ t x,
        (∃ g : PredL2 F P, (fun q => (g : Lp ℝ 2 (spaceTimeSample P)) q) =ᵐ[spaceTimeSample P]
          fun q : ℝ × ℝ × Ω => kernelField K t x Φ q.1 q.2.1 q.2.2) ∧
        ∀ g : PredL2 F P,
          (fun q => (g : Lp ℝ 2 (spaceTimeSample P)) q) =ᵐ[spaceTimeSample P]
            (fun q : ℝ × ℝ × Ω => kernelField K t x Φ q.1 q.2.1 q.2.2) →
          (fun ω => J g ω) =ᵐ[P] Ψ t x := by
  have hW' := (isWhiteNoise_iff F W).mp hW
  obtain ⟨Ψ, hΨm, hΨ⟩ := WalshIntegral.Modification.exists_predictable_modification hW'
    (causalKernelEquiv K) Φ hΦ hfin
  refine ⟨Ψ, hΨm, fun t x => ?_⟩
  have hd := (WalshIntegral.Modification.kernelField_inDomain_iff (F := F) (P := P)
    (causalKernelEquiv K) t x Φ hΦ).mpr (hfin t x)
  refine ⟨⟨WalshIntegral.Integral.toPredL2 _ hd, WalshIntegral.Integral.toPredL2_ae _ hd⟩,
    fun g hg => ?_⟩
  have hclass : g = WalshIntegral.Integral.toPredL2 _ hd :=
    Subtype.ext (Lp.ext (hg.trans (WalshIntegral.Integral.toPredL2_ae _ hd).symm))
  rw [eq_walshL2 hW hJ, hclass]
  exact (WalshIntegral.Integral.walshT_ae_eq hW' _ hd).symm.trans (hΨ t x)

end Statements

end WalshIntegralPalomar.Bridge
