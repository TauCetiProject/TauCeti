/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Basic
public import TauCeti.Algebra.Module.EvenFunction
public import TauCeti.LinearAlgebra.BilinearForm.Isometry
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import TauCeti.Algebra.Module.Equiv.AutCongr
import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.LinearAlgebra.Determinant.Idempotent
import TauCeti.LinearAlgebra.PerfectPairing.Finite
import TauCeti.LinearAlgebra.Trace.Negation
import TauCeti.RepresentationTheory.Heisenberg.Weil.Parity
import TauCeti.RepresentationTheory.Heisenberg.Weil.Projective
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.ProjectiveRepresentation.DeterminantNormalization

/-!
# The normalized finite Weil representation

Let `B : X × Y → k` be a perfect pairing over a finite field `k` of characteristic different from
two, with symplectic form `ω((x, y), (x', y')) = B x y' - B x' y` on `X × Y`, and let `ψ` be a
nontrivial additive character of `k`. Operators on the Schrödinger model `X → K` with Egorov
covariance for the symplectic group `Sp(ω)` exist and are unique up to scalars, so they form a
projective representation. Two linearizations `W : Sp(ω) →* GL(X → K)` with Egorov covariance
differ by a character of `Sp(ω)`, so a linearization is not unique when `Sp(ω)` has nontrivial
characters, as `Sp₂(𝔽₃)` does.

The **normalized Weil representation** (`LinearMap.IsNormalizedWeil`) is the linearization
satisfying the parity-determinant identity `det W(g) = (det W(g)|S⁺) ^ 2`, where `S⁺` is the space
of even functions. There is exactly one (`LinearMap.existsUnique_isNormalizedWeil`), including
for `Sp₂(𝔽₃)`. Twice the dimension of `S⁺` exceeds `|X|` by one, so rescaling a projective
lift `μ` by `det μ(g) / (det μ(g)|S⁺) ^ 2` makes it multiplicative, and no other scalar multiple
satisfies the identity (`LinearMap.eq_det_div_of_det_smul_eq_sq`): the normalized `W(g)` is this
rescaling of any lift `μ(g)` (`LinearMap.IsNormalizedWeil.apply_eq_smul`).

The normalization is intrinsic to the symplectic space, not to its polarization. If a linear
isometry `e` carries the symplectic space of `B` to that of a second pairing `B'`, and `T`
intertwines the two Schrödinger models along `e`, then conjugation by `T` and `e` carries the
normalized Weil representation of `B` to that of `B'` (`LinearMap.IsNormalizedWeil.congr`), so
`T W(g) = W'(e g e⁻¹) T` exactly (`LinearMap.IsNormalizedWeil.apply_congr`). The reason is that `T`
carries parity, and hence the even functions, of one model to those of the other.

The determinant on `S⁺` is written `det (e * W(g) + 1 - e)` for the even projector
`e = TauCeti.evenPart`; this equals `det (W(g)|S⁺)` because Egorov covariance makes `W(g)` commute
with parity. For the evaluation pairing `Module.Dual.eval k X` of `X` with its dual, `ω` is the
standard form `((x, y), (x', y')) ↦ y' x - y x'` on `X × X*`. The coefficient field `K` may be any
algebraically closed field of characteristic zero, such as `ℂ`, and `ψ` need not be injective.

## References

* M. Neuhauser, *An explicit construction of the metaplectic representation over a finite field*,
  J. Lie Theory 12 (2002), 15–30, Theorems 4.2 and 4.3.
-/

public section

noncomputable section

open Multiplicative TauCeti Module
open LinearMap (BilinForm isometryGroup)

attribute [local instance] trivialMulDistribMulAction

namespace LinearMap

section Defs

variable {k X Y K : Type*} [CommRing k] [AddCommGroup X] [Module k X] [AddCommGroup Y]
  [Module k Y] [CommRing K] [Invertible (2 : k)] [Invertible (2 : K)]

/-- A homomorphism `W` from the symplectic group of `ω((x, y), (x', y')) = B x y' - B x' y` to the
automorphisms of the Schrödinger model `X → K` is a **normalized Weil representation** for `ψ` if
it has Egorov covariance, `W(g) π(t, v) W(g)⁻¹ = π(t, g v)`, and satisfies the parity-determinant
identity `det W(g) = det (e * W(g) + 1 - e) ^ 2` for the even projector `e`. When `B` is a perfect
pairing over a finite field of characteristic different from two, `K` is algebraically closed of
characteristic zero and `ψ ≠ 1`, then `W(g)` commutes with `e`
(`LinearMap.IsNormalizedWeil.commute_evenPart`), and the right-hand side is the square of the
determinant of `W(g)` on the even functions. -/
structure IsNormalizedWeil (B : X →ₗ[k] Y →ₗ[k] k) (ψ : AddChar k K)
    (W : isometryGroup (B.polarizedForm - B.polarizedForm.flip) →* ((X → K) ≃ₗ[K] (X → K))) :
    Prop where
  /-- Egorov covariance: `W(g)` conjugates the Schrödinger operator of `(t, v)` into that of
  `(t, g v)`. -/
  apply_schroedinger (g : isometryGroup (B.polarizedForm - B.polarizedForm.flip)) (p) (f : X → K) :
    W g (B.schroedinger ψ K p f) =
      B.schroedinger ψ K ⟨p.left, ofAdd ((g : (X × Y) ≃ₗ[k] (X × Y)) p.right.toAdd)⟩ (W g f)
  /-- The parity-determinant identity `det W(g) = det (e * W(g) + 1 - e) ^ 2`, which is
  `det W(g) = (det W(g)|S⁺) ^ 2` when `W(g)` commutes with the even projector `e`. -/
  det_eq_sq (g : isometryGroup (B.polarizedForm - B.polarizedForm.flip)) :
    (W g : Module.End K (X → K)).det =
      (evenPart K X K * (W g : Module.End K (X → K)) + 1 - evenPart K X K).det ^ 2

end Defs

section Finite

variable {k X Y K : Type*} [Field k] [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [Finite k] [Finite X] [Field K] [CharZero K] [IsAlgClosed K] [Invertible (2 : k)]
  [Invertible (2 : K)] (B : X →ₗ[k] Y →ₗ[k] k) [B.IsPerfPair] (ψ : AddChar k K)

/-- **Existence of the normalized Weil representation.** For a nontrivial `ψ`, some homomorphism
from the symplectic group of `B` to the automorphisms of the Schrödinger model has Egorov
covariance and satisfies the parity-determinant identity. -/
theorem exists_isNormalizedWeil (hψ : ψ ≠ 1) : ∃ W, B.IsNormalizedWeil ψ W := by
  obtain ⟨A, α, hA, hcov⟩ := exists_isProjectiveRep_schroedinger B ψ hψ
  obtain ⟨W, hWA, hdet⟩ := hA.exists_monoidHom_det_eq_sq isIdempotentElem_evenPart
    (fun g ↦ (commute_evenPart_of_schroedinger_intertwines B ψ hψ g (A g) (hcov g)).symm)
    (finrank_add_one_eq_two_mul_finrank_range_evenPart k)
  refine ⟨W, fun g p f ↦ ?_, hdet⟩
  rw [hWA, hWA, hcov, map_smul]

/-- For `ψ ≠ 1`, a normalized Weil representation commutes with parity: each `W(g)` commutes with
the even projector, so `det (e * W(g) + 1 - e)` in `LinearMap.IsNormalizedWeil.det_eq_sq` is the
determinant of `W(g)` on the even functions. -/
theorem IsNormalizedWeil.commute_evenPart (hψ : ψ ≠ 1)
    {W : isometryGroup (B.polarizedForm - B.polarizedForm.flip) →* ((X → K) ≃ₗ[K] (X → K))}
    (hW : B.IsNormalizedWeil ψ W) (g : isometryGroup (B.polarizedForm - B.polarizedForm.flip)) :
    Commute (W g : Module.End K (X → K)) (evenPart K X K) :=
  commute_evenPart_of_schroedinger_intertwines B ψ hψ g (W g) (hW.apply_schroedinger g)

/-- **The normalized Weil representation through any lift.** Let `ψ ≠ 1`. If `μ` is an automorphism
of the Schrödinger model with the Egorov covariance of `g`, then the normalized `W(g)` is
`κ • μ` with `κ = det μ / (det μ|S⁺) ^ 2`. In particular `κ • μ` does not depend on the choice of
`μ`. -/
theorem IsNormalizedWeil.apply_eq_smul (hψ : ψ ≠ 1)
    {W : isometryGroup (B.polarizedForm - B.polarizedForm.flip) →* ((X → K) ≃ₗ[K] (X → K))}
    (hW : B.IsNormalizedWeil ψ W) (g : isometryGroup (B.polarizedForm - B.polarizedForm.flip))
    (μ : (X → K) ≃ₗ[K] (X → K))
    (hμ : ∀ p f, μ (B.schroedinger ψ K p f) =
      B.schroedinger ψ K ⟨p.left, ofAdd ((g : (X × Y) ≃ₗ[k] (X × Y)) p.right.toAdd)⟩ (μ f))
    (f : X → K) :
    W g f = ((μ : Module.End K (X → K)).det /
      (evenPart K X K * (μ : Module.End K (X → K)) + 1 - evenPart K X K).det ^ 2) • μ f := by
  have := isIrreducible_schroedinger B ψ hψ
  -- `μ⁻¹ W(g)` commutes with the Schrödinger representation, so it is a scalar `c`.
  obtain ⟨c, hc⟩ := Representation.IsIrreducible.exists_forall_apply_eq_smul
    (ρ := B.schroedinger ψ K) (μ.symm.toLinearMap ∘ₗ (W g).toLinearMap) fun p f ↦ by
      apply μ.injective
      simp [hW.apply_schroedinger, hμ]
  have hc' (f : X → K) : W g f = c • μ f := by
    simpa using congrArg μ (hc f)
  have hWc : (W g : Module.End K (X → K)) = c • (μ : Module.End K (X → K)) :=
    LinearMap.ext hc'
  have hc0 : c ≠ 0 := by
    rintro rfl
    have h1 : W g 1 = W g 0 := by rw [hc', zero_smul, map_zero]
    simpa using congrFun ((W g).injective h1) 0
  have hs : (evenPart K X K * (μ : Module.End K (X → K)) + 1 - evenPart K X K).det ≠ 0 :=
    (isUnit_det_mul_add_one_sub isIdempotentElem_evenPart
      ((Module.End.isUnit_iff _).2 μ.bijective)
      (commute_evenPart_of_schroedinger_intertwines B ψ hψ g μ hμ).symm).ne_zero
  -- The parity-determinant identity for `c • μ` fixes `c`.
  have hdet := hW.det_eq_sq g
  rw [hWc] at hdet
  rw [hc', eq_det_div_of_det_smul_eq_sq isIdempotentElem_evenPart
    (finrank_add_one_eq_two_mul_finrank_range_evenPart k) hs hc0 hdet]

/-- **Uniqueness of the normalized Weil representation.** For a nontrivial `ψ`, two normalized
Weil representations are equal. Egorov covariance alone determines each `W(g)` only up to a
nonzero scalar; the parity-determinant identity fixes that scalar. -/
theorem IsNormalizedWeil.unique (hψ : ψ ≠ 1)
    {W W' : isometryGroup (B.polarizedForm - B.polarizedForm.flip) →* ((X → K) ≃ₗ[K] (X → K))}
    (hW : B.IsNormalizedWeil ψ W) (hW' : B.IsNormalizedWeil ψ W') : W = W' := by
  refine MonoidHom.ext fun g ↦ LinearEquiv.ext fun f ↦ ?_
  have h0 : (W' g : Module.End K (X → K)).det ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact (LinearEquiv.det (W' g)).ne_zero
  rw [hW.apply_eq_smul B ψ hψ g (W' g) (hW'.apply_schroedinger g), ← hW'.det_eq_sq g,
    div_self h0, one_smul]

/-- **The normalized finite Weil representation.** Over a finite field of characteristic
different from two, for a perfect pairing `B` and a nontrivial additive character `ψ`, exactly one
homomorphism from the symplectic group of `B` to the automorphisms of the Schrödinger model has
Egorov covariance and satisfies `det W(g) = (det W(g)|S⁺) ^ 2`. This includes `Sp₂(𝔽₃)`, where
twisting by a character of order three gives other linearizations with Egorov covariance. -/
theorem existsUnique_isNormalizedWeil (hψ : ψ ≠ 1) : ∃! W, B.IsNormalizedWeil ψ W := by
  obtain ⟨W, hW⟩ := exists_isNormalizedWeil B ψ hψ
  exact ⟨W, hW, fun W' hW' ↦ hW'.unique B ψ hψ hW⟩

end Finite

section Transport

variable {k X Y X' Y' K : Type*} [Field k] [AddCommGroup X] [Module k X] [AddCommGroup Y]
  [Module k Y] [AddCommGroup X'] [Module k X'] [AddCommGroup Y'] [Module k Y']
  [Finite k] [Finite X] [Field K] [CharZero K] [IsAlgClosed K] [Invertible (2 : k)]
  [Invertible (2 : K)] (B : X →ₗ[k] Y →ₗ[k] k) [B.IsPerfPair] (ψ : AddChar k K)
  {B' : X' →ₗ[k] Y' →ₗ[k] k}
  (e : (X × Y) ≃ₗ[k] (X' × Y'))
  (he : ∀ v w, (B'.polarizedForm - B'.polarizedForm.flip) (e v) (e w) =
    (B.polarizedForm - B.polarizedForm.flip) v w)
  (T : (X → K) ≃ₗ[K] (X' → K))

/-- **Transport of the normalized Weil representation.** Let `e` be a linear isometry from the
symplectic space of `B` to that of a second pairing `B'`, and let `T` intertwine the Schrödinger
model of `B` with that of `B'` along `e`. Conjugating a normalized Weil representation `W` of `B`
by `T`, and its argument by `e`, gives a normalized Weil representation of `B'`: both Egorov
covariance and the parity-determinant identity are preserved. -/
theorem IsNormalizedWeil.congr (hψ : ψ ≠ 1)
    {W : isometryGroup (B.polarizedForm - B.polarizedForm.flip) →* ((X → K) ≃ₗ[K] (X → K))}
    (hW : B.IsNormalizedWeil ψ W)
    (hT : ∀ p f, T (B.schroedinger ψ K p f) =
      B'.schroedinger ψ K ⟨p.left, ofAdd (e p.right.toAdd)⟩ (T f)) :
    B'.IsNormalizedWeil ψ (((LinearEquiv.autCongr T).toMonoidHom.comp W).comp
      (LinearMap.isometryGroupCongr e he).symm.toMonoidHom) where
  apply_schroedinger g p f := by
    -- `T⁻¹` carries the Schrödinger operator of `p` to that of `e⁻¹ p`.
    have hTs : T.symm (B'.schroedinger ψ K p f) =
        B.schroedinger ψ K ⟨p.left, ofAdd (e.symm p.right.toAdd)⟩ (T.symm f) := by
      apply T.injective
      rw [LinearEquiv.apply_symm_apply, hT, LinearEquiv.apply_symm_apply]
      simp
    have hg : e (((LinearMap.isometryGroupCongr e he).symm g : (X × Y) ≃ₗ[k] (X × Y))
        (e.symm p.right.toAdd)) = (g : (X' × Y') ≃ₗ[k] (X' × Y')) p.right.toAdd := by
      simp
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, LinearEquiv.autCongr_apply_apply]
    rw [hTs, hW.apply_schroedinger, hT]
    simp only [toAdd_ofAdd, hg]
  det_eq_sq g := by
    set w : Module.End K (X → K) := (W ((LinearMap.isometryGroupCongr e he).symm g) :)
    have hconj : ((LinearEquiv.autCongr T (W ((LinearMap.isometryGroupCongr e he).symm g)) :
        (X' → K) ≃ₗ[K] (X' → K)) : Module.End K (X' → K)) = T.conjRingEquiv w :=
      LinearMap.ext fun _ ↦ by simp [w]
    have hE : T.conjRingEquiv (evenPart K X K) = evenPart K X' K :=
      (T.conjRingEquiv_apply_eq_conj _).trans
        (conj_evenPart_of_schroedinger_intertwines B ψ hψ e T hT)
    -- Conjugation by `T` carries the even-part expression for `w` to the one for `T w T⁻¹`.
    have key : T.conjRingEquiv (evenPart K X K * w + 1 - evenPart K X K) =
        evenPart K X' K * T.conjRingEquiv w + 1 - evenPart K X' K := by
      simp [hE]
    -- Conjugation by `T` preserves determinants.
    have hdet (a : Module.End K (X → K)) : (T.conjRingEquiv a).det = a.det := by
      rw [T.conjRingEquiv_apply_eq_conj, LinearEquiv.conj_apply, LinearMap.comp_assoc,
        LinearMap.det_conj]
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hconj]
    rw [← key, hdet, hdet]
    exact hW.det_eq_sq _

/-- **Normalized Weil representations of two polarized models are conjugate.** If `e` is a
linear isometry between the symplectic spaces of `B` and `B'` and `T` intertwines their
Schrödinger models along `e`, then `T` intertwines the normalized Weil representations along
conjugation by `e`, `T W(g) = W'(e g e⁻¹) T`, exactly and with no scalar factor. -/
theorem IsNormalizedWeil.apply_congr (hψ : ψ ≠ 1) [B'.IsPerfPair]
    {W : isometryGroup (B.polarizedForm - B.polarizedForm.flip) →* ((X → K) ≃ₗ[K] (X → K))}
    (hW : B.IsNormalizedWeil ψ W)
    {W' : isometryGroup (B'.polarizedForm - B'.polarizedForm.flip) →* ((X' → K) ≃ₗ[K] (X' → K))}
    (hW' : B'.IsNormalizedWeil ψ W')
    (hT : ∀ p f, T (B.schroedinger ψ K p f) =
      B'.schroedinger ψ K ⟨p.left, ofAdd (e p.right.toAdd)⟩ (T f))
    (g : isometryGroup (B.polarizedForm - B.polarizedForm.flip)) (f : X → K) :
    T (W g f) = W' (LinearMap.isometryGroupCongr e he g) (T f) := by
  have := IsPerfPair.finite_right B
  have : Finite X' := (Finite.of_equiv _ e.toEquiv).of_surjective Prod.fst Prod.fst_surjective
  rw [← (hW.congr B ψ e he T hψ hT).unique B' ψ hψ hW']
  simp

end Transport

end LinearMap
