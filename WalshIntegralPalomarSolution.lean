module

public import WalshIntegralPalomarDefs
import WalshIntegralPalomarBridge

/-!
# Proofs of the Palomar statements of `walsh-integral-lean`

The statements below are those of `WalshIntegralPalomarChallenge.lean`, word for word, over the
definitions of `WalshIntegralPalomarDefs.lean`: the Challenge up to and including its
end-of-definitions marker line, byte for byte, then an empty line and the line that closes the
namespace. Each proof below is written as one line, `exact Bridge.<name> <arguments>`, applying
the lemma of the same name in `WalshIntegralPalomarBridge.lean`, which proves the statement from
the library theorem that the docstring names. `scripts/check_palomar_defs.py` checks the text of
this file against the Challenge: from the Statements heading on, each `sorry` there becomes that
line here, and nothing else differs. It does not parse Lean.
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
  exact Bridge.exists_completed_whiteNoise

section Adapted

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- **Predictable fields are adapted.** For a predictable `f`, every time `t ≥ 0` and every space
point `x`, the section `ω ↦ f (t, x, ω)` is `F t`-measurable. (Library:
`Predictable.measurable_timeSection`.) -/
theorem measurable_timeSection (F : Filtration ℝ≥0 mΩ)
    {f : ℝ × ℝ × Ω → ℝ} (hf : Measurable[predictableSigma F] f)
    (t : ℝ≥0) (x : ℝ) :
    Measurable[F t] (fun ω => f ((t : ℝ), x, ω)) := by
  exact Bridge.measurable_timeSection F hf t x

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
  exact Bridge.eLpNorm_sum_sq_le P ℱ hp d hadapted hLp hcentered n

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {W : H →L[ℝ] Lp ℝ 2 P}

/-- **Walsh's integral exists and is unique.** For a white noise `W` relative to `F` there is
exactly one continuous linear map from predictable `L²` integrands to `L²(P)` that agrees with the
elementary integral. (Library: `Integral.walshL2` and `Integral.walshL2_unique`.) -/
theorem existsUnique_extendsElementary (hW : IsWhiteNoise P F W) :
    ∃! J : PredL2 F P →L[ℝ] Lp ℝ 2 P, ExtendsElementary F W J := by
  exact Bridge.existsUnique_extendsElementary hW

/-- **Itô isometry.** `E[(∫ G dW)²] = E ∫₀^∞ ∫ G(s, y)² dy ds` for every predictable `L²` integrand
`G`. (Library: `Integral.integral_sq_walshL2`.) -/
theorem integral_sq_eq (hW : IsWhiteNoise P F W) {J : PredL2 F P →L[ℝ] Lp ℝ 2 P}
    (hJ : ExtendsElementary F W J) (G : PredL2 F P) :
    (∫ ω, (J G ω) ^ 2 ∂P) = ∫ q : ℝ × ℝ × Ω, (G.val q) ^ 2 ∂spaceTimeSample P := by
  exact Bridge.integral_sq_eq hW hJ G

/-- **Mean zero.** `E[∫ G dW] = 0` for every predictable `L²` integrand `G`.
(Library: `Integral.integral_walshL2`.) -/
theorem integral_eq_zero (hW : IsWhiteNoise P F W) {J : PredL2 F P →L[ℝ] Lp ℝ 2 P}
    (hJ : ExtendsElementary F W J) (G : PredL2 F P) :
    ∫ ω, J G ω ∂P = 0 := by
  exact Bridge.integral_eq_zero hW hJ G

/-- A predictable field `G` with finite mixed norm `∫₀^∞ ∫ ‖G(s, y, ·)‖²_{L^p(P)} dy ds`, `p ≥ 2`,
has a predictable `L²` class, so the moment bound below is never vacuous. (Library:
`MomentBound.inDomain_of_mixedNormSq_lt_top`.) -/
theorem exists_predL2_of_mixedNormSq_lt_top {p : ℝ} (hp : 2 ≤ p) (G : ℝ → ℝ → Ω → ℝ)
    (hG : Measurable[predictableSigma F] (fun q : ℝ × ℝ × Ω => G q.1 q.2.1 q.2.2))
    (hfin : mixedNormSq P p G < ⊤) :
    ∃ g : PredL2 F P, (fun q => (g : Lp ℝ 2 (spaceTimeSample P)) q) =ᵐ[spaceTimeSample P]
      fun q : ℝ × ℝ × Ω => G q.1 q.2.1 q.2.2 := by
  exact Bridge.exists_predL2_of_mixedNormSq_lt_top hp G hG hfin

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
  exact Bridge.eLpNorm_sq_le hW hJ hp G hG hfin g hg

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
  exact Bridge.exists_predictable_modification hW hJ K Φ hΦ hfin

end Statements

end WalshIntegralPalomar
