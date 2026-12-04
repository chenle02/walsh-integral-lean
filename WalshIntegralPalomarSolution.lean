module

public import WalshIntegralPalomarDefs
import WalshIntegralPalomarBridge

/-!
# Proofs of the Palomar statements of `walsh-integral-lean`

The statements below are those of `WalshIntegralPalomarChallenge.lean`, word for word, over the
definitions of `WalshIntegralPalomarDefs.lean`, which is the Challenge's definition block byte for
byte (`scripts/check_palomar_defs.py` checks both copies). Each proof applies the library theorem
that the statement's docstring names, through the conversions of
`WalshIntegralPalomarBridge.lean`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace WalshIntegralPalomar

/-! ## Statements -/

section Statements

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators

/-- **White noise exists.** On the completion of the countable product of standard Gaussian measures
there are a filtration `F`, a white noise `W` relative to `F` for which `F` is the completed natural
filtration, a Hilbert basis `e` of `H` and Gaussians `ξ n` (the coordinates, almost surely) with
`W h = ∑ₙ ⟨h, e n⟩ ξ n` in `L²`. (Library: `WhiteNoise.exists_completed_whiteNoise`.) -/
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
  exact ⟨F, W, e, ξ, (Bridge.isWhiteNoise_iff F W).mpr hW, hN, hξ, hT⟩

section Adapted

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- **Predictable fields are adapted.** For a predictable `f`, every time `t ≥ 0` and every space
point `x`, the section `ω ↦ f (t, x, ω)` is `F t`-measurable. (Library:
`Predictable.measurable_timeSection`.) -/
theorem measurable_timeSection (F : Filtration ℝ≥0 mΩ)
    {f : ℝ × ℝ × Ω → ℝ} (hf : Measurable[predictableSigma F] f)
    (t : ℝ≥0) (x : ℝ) :
    Measurable[F t] (fun ω => f ((t : ℝ), x, ω)) := by
  exact WalshIntegral.Predictable.measurable_timeSection F hf t x

end Adapted

/-- **Rio's inequality** for real martingale differences, `p ≥ 2`:
`‖∑_{k<n} d k‖²_p ≤ (p - 1) ∑_{k<n} ‖d k‖²_p`, where `d k` is `ℱ (k + 1)`-measurable, in `L^p`, and
has conditional mean zero given `ℱ k`. E. Rio, *Moment inequalities for sums of dependent random
variables under projective conditions*, J. Theoret. Probab. 22 (2009) 146–163,
doi:10.1007/s10959-008-0155-9. (Library: `Rio.eLpNorm_sum_sq_le`.) -/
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

/-- **Walsh's integral exists and is unique.** For a white noise `W` relative to `F` there is
exactly one continuous linear map from predictable `L²` integrands to `L²(P)` that agrees with the
elementary integral. (Library: `Integral.walshL2` and `Integral.walshL2_unique`.) -/
theorem existsUnique_extendsElementary (hW : IsWhiteNoise P F W) :
    ∃! J : PredL2 F P →L[ℝ] Lp ℝ 2 P, ExtendsElementary F W J := by
  exact ⟨_, Bridge.extendsElementary_walshL2 hW, fun J hJ => Bridge.eq_walshL2 hW hJ⟩

/-- **Itô isometry.** `E[(∫ G dW)²] = E ∫₀^∞ ∫ G(s, y)² dy ds` for every predictable `L²` integrand
`G`. (Library: `Integral.integral_sq_walshL2`.) -/
theorem integral_sq_eq (hW : IsWhiteNoise P F W) {J : PredL2 F P →L[ℝ] Lp ℝ 2 P}
    (hJ : ExtendsElementary F W J) (G : PredL2 F P) :
    (∫ ω, (J G ω) ^ 2 ∂P) = ∫ q : ℝ × ℝ × Ω, (G.val q) ^ 2 ∂spaceTimeSample P := by
  rw [Bridge.eq_walshL2 hW hJ]
  exact WalshIntegral.Integral.integral_sq_walshL2 _ G

/-- **Mean zero.** `E[∫ G dW] = 0` for every predictable `L²` integrand `G`.
(Library: `Integral.integral_walshL2`.) -/
theorem integral_eq_zero (hW : IsWhiteNoise P F W) {J : PredL2 F P →L[ℝ] Lp ℝ 2 P}
    (hJ : ExtendsElementary F W J) (G : PredL2 F P) :
    ∫ ω, J G ω ∂P = 0 := by
  rw [Bridge.eq_walshL2 hW hJ]
  exact WalshIntegral.Integral.integral_walshL2 _ G

/-- A predictable field `G` with finite mixed norm `∫₀^∞ ∫ ‖G(s, y, ·)‖²_{L^p(P)} dy ds`, `p ≥ 2`,
has a predictable `L²` class, so the moment bound below is never vacuous. (Library:
`MomentBound.inDomain_of_mixedNormSq_lt_top`.) -/
theorem exists_predL2_of_mixedNormSq_lt_top {p : ℝ} (hp : 2 ≤ p) (G : ℝ → ℝ → Ω → ℝ)
    (hG : Measurable[predictableSigma F] (fun q : ℝ × ℝ × Ω => G q.1 q.2.1 q.2.2))
    (hfin : mixedNormSq P p G < ⊤) :
    ∃ g : PredL2 F P, (fun q => (g : Lp ℝ 2 (spaceTimeSample P)) q) =ᵐ[spaceTimeSample P]
      fun q : ℝ × ℝ × Ω => G q.1 q.2.1 q.2.2 := by
  have hd := WalshIntegral.MomentBound.inDomain_of_mixedNormSq_lt_top (F := F) (P := P) hp hG hfin
  exact ⟨WalshIntegral.Integral.toPredL2 G hd, WalshIntegral.Integral.toPredL2_ae G hd⟩

/-- **Real-`p` moment bound with constant `p - 1`.** For `p ≥ 2` and a predictable field `G` with
finite mixed norm, whose predictable `L²` class is `g`,
`‖∫ G dW‖²_{L^p(P)} ≤ (p - 1) ∫₀^∞ ∫ ‖G(s, y, ·)‖²_{L^p(P)} dy ds`. (Library:
`MomentBound.eLpNorm_walshT_sq_le`, where `bdgConst p = p - 1`.) -/
theorem eLpNorm_sq_le (hW : IsWhiteNoise P F W) {J : PredL2 F P →L[ℝ] Lp ℝ 2 P}
    (hJ : ExtendsElementary F W J) {p : ℝ} (hp : 2 ≤ p) (G : ℝ → ℝ → Ω → ℝ)
    (hG : Measurable[predictableSigma F] (fun q : ℝ × ℝ × Ω => G q.1 q.2.1 q.2.2))
    (hfin : mixedNormSq P p G < ⊤) (g : PredL2 F P)
    (hg : (fun q => (g : Lp ℝ 2 (spaceTimeSample P)) q) =ᵐ[spaceTimeSample P]
      fun q : ℝ × ℝ × Ω => G q.1 q.2.1 q.2.2) :
    eLpNorm (fun ω => J g ω) (ENNReal.ofReal p) P ^ 2 ≤
      ENNReal.ofReal (p - 1) * mixedNormSq P p G := by
  have hW' := (Bridge.isWhiteNoise_iff F W).mp hW
  have hd := WalshIntegral.MomentBound.inDomain_of_mixedNormSq_lt_top (F := F) (P := P) hp hG hfin
  have hclass : g = WalshIntegral.Integral.toPredL2 G hd :=
    Subtype.ext (Lp.ext (hg.trans (WalshIntegral.Integral.toPredL2_ae G hd).symm))
  have hJg : (fun ω => J g ω) =ᵐ[P] WalshIntegral.Integral.walshT hW' G := by
    rw [Bridge.eq_walshL2 hW hJ, hclass]
    exact (WalshIntegral.Integral.walshT_ae_eq hW' G hd).symm
  rw [eLpNorm_congr_ae hJg]
  exact WalshIntegral.MomentBound.eLpNorm_walshT_sq_le hW' hp G hG hfin

/-- **Stochastic convolutions have a predictable modification.** For a causal kernel `K` and a
predictable field `Φ` with `∫₀^∞ ∫ K(t, x, s, y)² E[Φ(s, y)²] dy ds < ∞` for every `(t, x)`, each
integrand `K(t, x, ·, ·) Φ` has a predictable `L²` class, and one predictable field `Ψ` satisfies
`∫ K(t, x, ·, ·) Φ dW = Ψ(t, x)`: for each fixed `(t, x)`, the equality holds `P`-almost surely. No
continuity of `Φ` is assumed.
(Library: `Modification.exists_predictable_modification`.) -/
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
  have hW' := (Bridge.isWhiteNoise_iff F W).mp hW
  obtain ⟨Ψ, hΨm, hΨ⟩ := WalshIntegral.Modification.exists_predictable_modification hW'
    (Bridge.causalKernelEquiv K) Φ hΦ hfin
  refine ⟨Ψ, hΨm, fun t x => ?_⟩
  have hd := (WalshIntegral.Modification.kernelField_inDomain_iff (F := F) (P := P)
    (Bridge.causalKernelEquiv K) t x Φ hΦ).mpr (hfin t x)
  refine ⟨⟨WalshIntegral.Integral.toPredL2 _ hd, WalshIntegral.Integral.toPredL2_ae _ hd⟩,
    fun g hg => ?_⟩
  have hclass : g = WalshIntegral.Integral.toPredL2 _ hd :=
    Subtype.ext (Lp.ext (hg.trans (WalshIntegral.Integral.toPredL2_ae _ hd).symm))
  rw [Bridge.eq_walshL2 hW hJ, hclass]
  exact (WalshIntegral.Integral.walshT_ae_eq hW' _ hd).symm.trans (hΨ t x)

end Statements

end WalshIntegralPalomar
