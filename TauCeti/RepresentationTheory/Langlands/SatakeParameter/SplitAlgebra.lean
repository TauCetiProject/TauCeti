/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.SatakeParameter.Basic

/-!
# Satake parameters for the unit group of a split algebra

Let `R` be a discrete valuation ring with finite residue field and fraction field `K`, and let `A`
be a `K`-algebra isomorphic to `M_n(K)`, for example the completion of a central simple algebra at a
place where it splits. An isomorphism `e : M_n(K) ≃ A` turns a representation of `Aˣ` into one of
`GL_n(K)`, and any two isomorphisms differ by an inner automorphism of `M_n(K)`. So the Satake
parameters of the representation of `GL_n(K)` do not depend on `e`, and they are attached to the
representation of `Aˣ`. If `A` is not split, there are no parameters.

This is how a representation of an inner form of `GL_n` over a global field gets a conjugacy class
in `GL_n(ℂ)` at the places where the inner form splits and the representation is spherical.

## Main definitions

* `Representation.HasSplitSatakeParameter`: Satake parameters of a representation of `Aˣ`.

## Main results

* `Representation.hasSplitSatakeParameter_iff_of_algEquiv`: any isomorphism `M_n(K) ≃ A` computes
  them, and `Representation.hasSplitSatakeParameter_matrix_iff`: for `A = M_n(K)` they are the
  Satake parameters.
* `Representation.HasSplitSatakeParameter.isConj`,
  `Representation.HasSplitSatakeParameter.congr_isConj`: they form one conjugacy class.
* `Representation.exists_hasSplitSatakeParameter_iff`: existence.
* `Representation.Equiv.hasSplitSatakeParameter_iff`,
  `Representation.hasSplitSatakeParameter_comp_mapEquiv_iff`: invariance under isomorphisms of the
  representation and of the algebra.
* `Representation.HasSplitSatakeParameter.apply_unitsMap_eq_one_and_det_eq`: the determinant of the
  parameter and the central character.

## References

* A. Borel, *Automorphic L-functions*, §§8 and 10.
-/

public section

open HeckeRing.GLn IsLocalRing Matrix

namespace Representation

variable (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Finite (ResidueField R)] [Field K] [Algebra R K] [IsFractionRing R K]
  {A B : Type*} [Semiring A] [Algebra K A] [Semiring B] [Algebra K B]
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {n : ℕ}

/-- **Satake parameters for a split algebra.** The element `t` of `GL_n(ℂ)` is a Satake parameter of
the representation `ρ` of `Aˣ` if there is an isomorphism `M_n(K) ≃ A` of `K`-algebras through which
`ρ` becomes a representation of `GL_n(K)` with Satake parameter `t`. -/
def HasSplitSatakeParameter (ρ : Representation ℂ Aˣ V) (t : GL (Fin n) ℂ) : Prop :=
  ∃ e : Matrix (Fin n) (Fin n) K ≃ₐ[K] A,
    HasSatakeParameter R (ρ.comp (Units.mapEquiv e.toMulEquiv : GL (Fin n) K →* Aˣ)) t

variable {R K} {ρ : Representation ℂ Aˣ V} {σ : Representation ℂ Aˣ W} {t t' : GL (Fin n) ℂ}

/-- The definition of a Satake parameter for a split algebra. -/
theorem hasSplitSatakeParameter_iff :
    ρ.HasSplitSatakeParameter R K t ↔ ∃ e : Matrix (Fin n) (Fin n) K ≃ₐ[K] A,
      HasSatakeParameter R (ρ.comp (Units.mapEquiv e.toMulEquiv : GL (Fin n) K →* Aˣ)) t :=
  .rfl

/-- Restriction along two isomorphisms of algebras is restriction along their composite. -/
private theorem comp_mapEquiv_comp_mapEquiv {C : Type*} [Semiring C] [Algebra K C]
    (e : C ≃ₐ[K] B) (f : B ≃ₐ[K] A) :
    (ρ.comp (Units.mapEquiv f.toMulEquiv : Bˣ →* Aˣ)).comp
        (Units.mapEquiv e.toMulEquiv : Cˣ →* Bˣ) =
      ρ.comp (Units.mapEquiv (e.trans f).toMulEquiv : Cˣ →* Aˣ) := by
  rw [MonoidHom.comp_assoc]
  exact congrArg ρ.comp (MonoidHom.ext fun _ ↦ Units.ext (by simp))

/-- **The Satake parameters do not depend on the splitting**: every isomorphism `M_n(K) ≃ A`
computes them. -/
theorem hasSplitSatakeParameter_iff_of_algEquiv (e : Matrix (Fin n) (Fin n) K ≃ₐ[K] A) :
    ρ.HasSplitSatakeParameter R K t ↔
      HasSatakeParameter R (ρ.comp (Units.mapEquiv e.toMulEquiv : GL (Fin n) K →* Aˣ)) t := by
  refine ⟨fun ⟨e', h⟩ ↦ ?_, fun h ↦ ⟨e, h⟩⟩
  have he : (e'.trans e.symm).trans e = e' := AlgEquiv.ext fun x ↦ by simp
  rwa [← hasSatakeParameter_comp_mapEquiv_iff (e'.trans e.symm), comp_mapEquiv_comp_mapEquiv, he]

/-- For the matrix algebra itself these are the Satake parameters of a representation of
`GL_n(K)`. -/
@[simp]
theorem hasSplitSatakeParameter_matrix_iff {ρ : Representation ℂ (GL (Fin n) K) V} :
    ρ.HasSplitSatakeParameter R K t ↔ ρ.HasSatakeParameter R t := by
  rw [hasSplitSatakeParameter_iff_of_algEquiv .refl]
  exact hasSatakeParameter_comp_mapEquiv_iff .refl

/-- **Existence.** A representation of `Aˣ` has a Satake parameter exactly if `A` is split and, for
some isomorphism `M_n(K) ≃ A`, the spherical Hecke algebra acts through a character on the nonzero
space of vectors fixed by the image of `GL_n(R)`. -/
theorem exists_hasSplitSatakeParameter_iff :
    (∃ t : GL (Fin n) ℂ, ρ.HasSplitSatakeParameter R K t) ↔
      ∃ (e : Matrix (Fin n) (Fin n) K ≃ₐ[K] A) (θ : _), HasSphericalCharacter
        (integralGL R K (Fin n)) (ρ.comp (Units.mapEquiv e.toMulEquiv : GL (Fin n) K →* Aˣ)) θ := by
  simp only [hasSplitSatakeParameter_iff, ← exists_hasSatakeParameter_iff]
  exact exists_comm

namespace HasSplitSatakeParameter

/-- Only a split algebra has representations with a Satake parameter. -/
theorem nonempty_algEquiv (h : ρ.HasSplitSatakeParameter R K t) :
    Nonempty (Matrix (Fin n) (Fin n) K ≃ₐ[K] A) :=
  let ⟨e, _⟩ := h
  ⟨e⟩

/-- A Satake parameter is semisimple. -/
theorem isSemisimple (h : ρ.HasSplitSatakeParameter R K t) :
    Module.End.IsSemisimple t.val.mulVecLin :=
  let ⟨_, h⟩ := h
  h.isSemisimple

/-- **The Satake parameter is unique up to conjugation.** -/
theorem isConj (h : ρ.HasSplitSatakeParameter R K t) (h' : ρ.HasSplitSatakeParameter R K t') :
    IsConj t t' := by
  obtain ⟨e, h⟩ := h
  exact h.isConj ((hasSplitSatakeParameter_iff_of_algEquiv e).1 h')

/-- A conjugate of a Satake parameter is a Satake parameter. -/
theorem congr_isConj (h : ρ.HasSplitSatakeParameter R K t) (ht : IsConj t t') :
    ρ.HasSplitSatakeParameter R K t' :=
  h.imp fun _ h ↦ h.congr_isConj ht

/-- **The Satake parameter and the central character.** If `Kˣ` acts on `ρ` through a character `ω`
and `ρ` has the Satake parameter `t`, then `ω` is trivial on `Rˣ`, and `det t = ω(ϖ)` for every
uniformizer `ϖ`. -/
theorem apply_unitsMap_eq_one_and_det_eq (h : ρ.HasSplitSatakeParameter R K t) {ω : Kˣ →* ℂˣ}
    (hω : ∀ z v, ρ (Units.map (algebraMap K A : K →* A) z) v = (ω z : ℂ) • v)
    {ϖ : R} {π : Kˣ} (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) :
    (∀ u : Rˣ, ω (Units.map (algebraMap R K : R →* K) u) = 1) ∧
      GeneralLinearGroup.det t = ω π := by
  obtain ⟨e, h⟩ := h
  refine h.apply_unitsMap_eq_one_and_det_eq (fun z v ↦ ?_) hϖ hπ
  have hz : (Units.mapEquiv e.toMulEquiv : GL (Fin n) K →* Aˣ) (GeneralLinearGroup.scalar _ z) =
      Units.map (algebraMap K A : K →* A) z :=
    Units.ext <| by simpa [Matrix.algebraMap_eq_diagonal, Pi.algebraMap_def] using e.commutes z
  rw [← hω, MonoidHom.comp_apply, hz]

end HasSplitSatakeParameter

/-- Isomorphic representations of `Aˣ` have the same Satake parameters. -/
theorem Equiv.hasSplitSatakeParameter_iff (e : ρ.Equiv σ) :
    ρ.HasSplitSatakeParameter R K t ↔ σ.HasSplitSatakeParameter R K t :=
  exists_congr fun _ ↦ (e.res _).hasSatakeParameter_iff

/-- **Transport along an isomorphism of algebras** does not change the Satake parameters. -/
@[simp]
theorem hasSplitSatakeParameter_comp_mapEquiv_iff (f : B ≃ₐ[K] A) :
    HasSplitSatakeParameter R K (ρ.comp (Units.mapEquiv f.toMulEquiv : Bˣ →* Aˣ)) t ↔
      ρ.HasSplitSatakeParameter R K t := by
  simp only [hasSplitSatakeParameter_iff, comp_mapEquiv_comp_mapEquiv]
  refine ⟨fun ⟨e, h⟩ ↦ ⟨e.trans f, h⟩, fun ⟨e, h⟩ ↦ ⟨e.trans f.symm, ?_⟩⟩
  have he : (e.trans f.symm).trans f = e := AlgEquiv.ext fun x ↦ by simp
  rwa [he]

end Representation
