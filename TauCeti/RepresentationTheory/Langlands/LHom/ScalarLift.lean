/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.DeterminantSatake
public import TauCeti.RepresentationTheory.Langlands.LHom.WeakLift
public import TauCeti.RepresentationTheory.Langlands.SatakeParameter.Newform
import TauCeti.LinearAlgebra.Matrix.Charpoly.Diagonal
import TauCeti.NumberTheory.ModularForms.LevelOne.Newform
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Norm
import TauCeti.RepresentationTheory.Langlands.NewformSatake
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing

/-!
# Weak lifts along scalar L-homomorphisms

Let `φ : ᴸGL_n → ᴸGL_m` be an L-homomorphism whose matrix part takes values in the scalar matrices,
for example `(z, w) ↦ (diag(z, …, z), w)` for `n = 1`. We show that two kinds of representations of
`GL_m(𝔸ᶠ)` are not weak lifts of any representation along `φ`, provided that there are Frobenius
elements at enough places:

* for `m = 2` and over `ℚ`, the representation `π_f` of a newform `f`
  (`HeckeRing.GL2.Newform.not_isWeakLift_finiteRepresentation`), if there are Frobenius elements at
  almost all primes;
* for `m ≥ 2` and over any number field, the one-dimensional representation `μ ∘ det` of a Hecke
  character `μ`
  (`TauCeti.GlobalNumberFields.HeckeCharacter.not_isWeakLift_detRepresentation`), if there are
  Frobenius elements at infinitely many places.

This is the reason why Langlands' principle of functoriality does not promise a cuspidal lift, or
even one in the discrete spectrum: the discrete automorphic representations of `GL₂` are the
cuspidal ones and the `μ ∘ det`, whereas the lift of a Hecke character `χ` along
`(z, w) ↦ (diag(z, z), w)` is the isobaric sum `χ ⊞ χ`. For the cuspidal representations only those
of newforms over `ℚ` are treated here.

## Main results

* `TauCeti.Langlands.LHom.IsWeakLift.eventually_exists_hasSatakeParameterAt_scalar`: weak lifts
  along `φ` have scalar Satake parameters at almost all places with a Frobenius element.
* `TauCeti.Langlands.not_eventually_exists_hasSatakeParameterAt_finiteRepresentation_scalar` and
  `TauCeti.Langlands.not_hasSatakeParameterAt_detRepresentation_scalar`: the parameters of `π_f` and
  of `μ ∘ det`.
* `HeckeRing.GL2.Newform.not_isWeakLift_finiteRepresentation` and
  `TauCeti.GlobalNumberFields.HeckeCharacter.not_isWeakLift_detRepresentation`: the consequences
  for weak lifts.

## The proof

A scalar Satake parameter `c` of `π_f` at `p` has `|c| = 1`, because its determinant is `χ(p)`. So
the normalised eigenvalue `λ(p) = 2 c` has `|λ(p)|² = 4`, but on average over the primes `|λ(p)|²`
is at most `1`
(`TauCeti.Langlands.not_eventually_exists_map_unitaryEigenvalue_satakeParameters_eq_pair_self`). The
parameter of `μ ∘ det` has the eigenvalues `μ(ϖ_v) q_v ^ ((m - 1) / 2 - j)`, which are not all
equal. This holds at every place, whereas a scalar parameter of `π_f` is excluded only at infinitely
many primes.

## References

* J. Arthur, *The principle of functoriality*, Bull. Amer. Math. Soc. 40 (2003).
* R. P. Langlands, *On the notion of an automorphic representation*, Proc. Sympos. Pure Math. 33
  (1979), Part 1.
-/

public section

open CategoryTheory Filter HeckeRing.GL2 HeckeRing.GLn IsDedekindDomain Matrix NumberField
  Rat.HeightOneSpectrum TauCeti.GlobalNumberFields
open TauCeti.GeneralLinear (coordinateHopfAlgebra)

namespace TauCeti.Langlands

/-- **A weak lift along the scalars has scalar Satake parameters** at almost all of the places that
have a Frobenius element. -/
theorem LHom.IsWeakLift.eventually_exists_hasSatakeParameterAt_scalar {O F : Type*} [CommRing O]
    [IsDedekindDomain O] [Ring.HasFiniteQuotients O] [Field F] [Algebra O F] [IsFractionRing O F]
    {W : Type*} [Group W] [TopologicalSpace W] {m n : ℕ}
    {φ : LHom (1 : W →* Aut (coordinateHopfAlgebra ℂ n)) (1 : W →* Aut (coordinateHopfAlgebra ℂ m))}
    {Φ : HeightOneSpectrum O → Set W} {V V' : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V'] [Module ℂ V'] {π : Representation ℂ (GL (Fin n) (FiniteAdeleRing O F)) V}
    {P : Representation ℂ (GL (Fin m) (FiniteAdeleRing O F)) V'} (h : φ.IsWeakLift Φ π P)
    (hφ : ∀ x, φ.generalLinearHom x ∈ (GeneralLinearGroup.scalar (Fin m)).range) :
    ∀ᶠ v in cofinite, (Φ v).Nonempty → ∃ c : ℂˣ,
      P.HasSatakeParameterAt v (GeneralLinearGroup.scalar (Fin m) c) := by
  filter_upwards [LHom.isWeakLift_iff.1 h] with v ⟨t, _, ht⟩ ⟨w, hw⟩
  obtain ⟨c, hc⟩ := hφ (t, w)
  exact ⟨c, hc ▸ ht w hw⟩

section Newform

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- **The Satake parameters of `π_f` are not almost always scalar**: for a newform `f`, there are
infinitely many primes at which `π_f` has no scalar Satake parameter. -/
theorem not_eventually_exists_hasSatakeParameterAt_finiteRepresentation_scalar (f : Newform N k) :
    ¬ ∀ᶠ v : HeightOneSpectrum ℤ in cofinite, ∃ c : ℂˣ,
      f.finiteRepresentation.HasSatakeParameterAt v (GeneralLinearGroup.scalar (Fin 2) c) := by
  intro h
  let e : HeightOneSpectrum (𝓞 ℚ) ≃ HeightOneSpectrum ℤ := primesEquiv.trans primesEquiv.symm
  refine not_eventually_exists_map_unitaryEigenvalue_satakeParameters_eq_pair_self f ?_
  filter_upwards [e.injective.tendsto_cofinite.eventually h,
    eventually_coprime_absNorm_asIdeal (NeZero.ne N)] with v ⟨c, hc⟩ hvN
  have he : e v = primePlace (prime_absNorm_asIdeal v) :=
    congrArg primesEquiv.symm (Subtype.ext (absNorm_asIdeal v).symm)
  rw [he] at hc
  refine ⟨c, (f.roots_charpoly_of_hasSatakeParameterAt _ hvN hc).symm.trans ?_⟩
  simp [roots_charpoly_diagonal]

/-- **The representation of a newform is not a weak lift along the scalars.** Let `φ` be an
L-homomorphism from `ᴸGL_n` to `ᴸGL₂` whose matrix part is scalar. For no representation `π` of
`GL_n(𝔸ᶠ)` over `ℚ` is the representation `π_f` of a newform `f` a weak lift of `π` along `φ`,
provided that there are Frobenius elements at almost all primes. -/
theorem _root_.HeckeRing.GL2.Newform.not_isWeakLift_finiteRepresentation (f : Newform N k)
    {W : Type*} [Group W] [TopologicalSpace W] {n : ℕ}
    {φ : LHom (1 : W →* Aut (coordinateHopfAlgebra ℂ n)) (1 : W →* Aut (coordinateHopfAlgebra ℂ 2))}
    (hφ : ∀ x, φ.generalLinearHom x ∈ (GeneralLinearGroup.scalar (Fin 2)).range)
    {Φ : HeightOneSpectrum ℤ → Set W} (hΦ : ∀ᶠ v in cofinite, (Φ v).Nonempty)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin n) (FiniteAdeleRing ℤ ℚ)) V) :
    ¬ φ.IsWeakLift Φ π f.finiteRepresentation := fun h ↦
  not_eventually_exists_hasSatakeParameterAt_finiteRepresentation_scalar f
    (hΦ.mp (h.eventually_exists_hasSatakeParameterAt_scalar hφ))

end Newform

section Determinant

variable {K : Type} [Field K] [NumberField K] {m : ℕ}

/-- For `m ≥ 1` the representation `μ ∘ det` of `GL_{m + 1}(𝔸ᶠ)` has a scalar Satake parameter at no
place. -/
theorem not_hasSatakeParameterAt_detRepresentation_scalar (hm : m ≠ 0) (μ : HeckeCharacter K)
    (v : HeightOneSpectrum (𝓞 K)) (c : ℂˣ) :
    ¬ (μ.detRepresentation (Fin (m + 1))).HasSatakeParameterAt v
      (GeneralLinearGroup.scalar (Fin (m + 1)) c) := by
  intro h
  obtain ⟨ϖ, π, hϖ, hπ⟩ := IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit
    (v.adicCompletionIntegers K) (v.adicCompletion K)
  obtain ⟨-, θ, hθ, hP⟩ := (Representation.hasSatakeParameter_iff hϖ hπ).1
    (Representation.hasSatakeParameterAt_iff.1 h)
  rw [v.natCard_residueField_adicCompletionIntegers_eq_absNorm, Nat.add_sub_cancel] at hP
  refine heckeSatake_singleton_ne_replicate hm v μ c
    ((glnHeckePolynomial_detRepresentation_eq_prod_iff hθ hϖ hπ).1 (hP.trans ?_)).symm
  have hsmul : (√(Ideal.absNorm v.asIdeal : ℝ) : ℂ) ^ m •
      (GeneralLinearGroup.scalar (Fin (m + 1)) c).val =
        diagonal fun _ ↦ (√(Ideal.absNorm v.asIdeal : ℝ) : ℂ) ^ m * c := by
    ext i j
    simp [diagonal_apply]
  rw [hsmul, charpoly_diagonal]
  simp [Multiset.map_replicate, Multiset.prod_replicate, pow_succ']

/-- **`μ ∘ det` is not a weak lift along the scalars.** Let `m ≥ 1` and let `φ` be an L-homomorphism
from `ᴸGL_n` to `ᴸGL_{m + 1}` whose matrix part is scalar. For no representation `π` of `GL_n(𝔸ᶠ)`
is the representation `μ ∘ det` of `GL_{m + 1}(𝔸ᶠ)` a weak lift of `π` along `φ`, provided that
there are Frobenius elements at infinitely many places. -/
theorem _root_.TauCeti.GlobalNumberFields.HeckeCharacter.not_isWeakLift_detRepresentation
    (hm : m ≠ 0) (μ : HeckeCharacter K) {W : Type*} [Group W] [TopologicalSpace W] {n : ℕ}
    {φ : LHom (1 : W →* Aut (coordinateHopfAlgebra ℂ n))
      (1 : W →* Aut (coordinateHopfAlgebra ℂ (m + 1)))}
    (hφ : ∀ x, φ.generalLinearHom x ∈ (GeneralLinearGroup.scalar (Fin (m + 1))).range)
    {Φ : HeightOneSpectrum (𝓞 K) → Set W} (hΦ : ∃ᶠ v in cofinite, (Φ v).Nonempty)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin n) (FiniteAdeleRing (𝓞 K) K)) V) :
    ¬ φ.IsWeakLift Φ π (μ.detRepresentation (Fin (m + 1))) := fun h ↦ by
  obtain ⟨v, hv, hΦv⟩ :=
    ((h.eventually_exists_hasSatakeParameterAt_scalar hφ).and_frequently hΦ).exists
  obtain ⟨c, hc⟩ := hv hΦv
  exact not_hasSatakeParameterAt_detRepresentation_scalar hm μ v c hc

end Determinant

/-! ### Check -/

/-- The representation of `Δ` is not a weak lift along the L-homomorphism that is trivial on the
matrix part. -/
example {W : Type*} [Group W] [TopologicalSpace W] {n : ℕ} {Φ : HeightOneSpectrum ℤ → Set W}
    (hΦ : ∀ᶠ v in cofinite, (Φ v).Nonempty) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin n) (FiniteAdeleRing ℤ ℚ)) V) :
    ¬ (LHom.ofContinuousMonoidHom n 1).IsWeakLift Φ π discriminantNewform.finiteRepresentation :=
  discriminantNewform.not_isWeakLift_finiteRepresentation
    (fun x ↦ ⟨1, by simp [LHom.generalLinearHom_ofContinuousMonoidHom_apply]⟩) hΦ π

end TauCeti.Langlands
