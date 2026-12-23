/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Semilinear
public import TauCeti.NumberTheory.LocalField.Unramified.Frobenius
public import TauCeti.RingTheory.Isocrystal.DecentBasis
import TauCeti.NumberTheory.LocalField.Unramified.DiscreteValuation
import TauCeti.NumberTheory.LocalField.Unramified.ResidueField
import TauCeti.RingTheory.Isocrystal.DecentBasis.Existence
import TauCeti.RingTheory.Isocrystal.DecentBasis.GeneralLinearGroup

/-!
# Newton slopes over the completed maximal unramified extension

Let `E` be a nonarchimedean local field, `Breve E` the completion of its maximal unramified
extension, and `σ` the arithmetic Frobenius of `Breve E`. The ring of integers of `Breve E` is a
complete discrete valuation ring with algebraically closed residue field, every uniformizer `π` of
`E` is a uniformizer of it, and `σ` fixes `π` and lifts the `q`-power map, where `q` is the
cardinality of the residue field of `E`. So the
general results of `TauCeti.RingTheory.Isocrystal.DecentBasis.Existence` and
`TauCeti.RingTheory.Isocrystal.DecentBasis.GeneralLinearGroup` apply: every isocrystal over
`Breve E` has exactly one Newton vector, and the `σ`-conjugacy classes in `GL_n(Breve E)` correspond
to the Newton vectors of length `n`. This holds in both characteristics.

## Main definitions

* `TauCeti.MaxUnramifiedCompletion.newtonVectorEquiv`: the bijection between the `σ`-conjugacy
  classes in `GL_n(Breve E)` and the Newton vectors of length `n`.

## Main results

* `TauCeti.MaxUnramifiedCompletion.existsUnique_isNewtonVector_hasNewtonSlopes`: for an injective
  `σ`-semilinear endomorphism of a finite-dimensional `Breve E`-vector space, exactly one Newton
  vector is a tuple of Newton slopes with respect to `π`.
* `TauCeti.MaxUnramifiedCompletion.newtonVectorEquiv_mk_eq_iff`: the class of `b` corresponds to `ν`
  exactly when `ν` is a tuple of Newton slopes of `x ↦ b σ(x)`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §§3–4.
-/

public section

open Matrix Module MonoidHom ValuativeRel
open scoped MatrixGroups

namespace TauCeti.MaxUnramifiedCompletion

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

variable (E) in
/-- The Frobenius of the ring of integers of `Breve E` lifts a nontrivial power of the Frobenius of
its residue field. -/
private theorem exists_residue_integerFrobenius_eq_pow :
    ∃ p f : ℕ, p.Prime ∧ CharP 𝓀[Breve E] p ∧ f ≠ 0 ∧
      ∀ x : 𝒪[Breve E], IsLocalRing.residue 𝒪[Breve E] (integerFrobenius E x) =
        IsLocalRing.residue 𝒪[Breve E] x ^ p ^ f := by
  obtain ⟨p, hp⟩ := CharP.exists 𝓀[E]
  have := Fintype.ofFinite 𝓀[E]
  obtain ⟨f, hp', hf⟩ := FiniteField.card 𝓀[E] p
  exact ⟨p, f, hp', charP_of_injective_algebraMap (algebraMap 𝓀[E] 𝓀[Breve E]).injective p,
    f.ne_zero, fun x ↦ by simp [Nat.card_eq_fintype_card, hf]⟩

/-- The two maps from the ring of integers of `E` to `Breve E` agree. -/
private theorem algebraMap_algebraMap_integer (x : 𝒪[E]) :
    algebraMap 𝒪[Breve E] (Breve E) (algebraMap 𝒪[E] 𝒪[Breve E] x) = algebraMap E (Breve E) x := by
  rw [Algebra.algebraMap_ofSubsemiring_apply]
  exact Valuation.HasExtension.val_algebraMap x

/-- The Frobenius of `Breve E` extends the Frobenius of its ring of integers. -/
private theorem frobenius_algebraMap_integer (x : 𝒪[Breve E]) :
    (frobenius E : Breve E →+* Breve E) (algebraMap 𝒪[Breve E] (Breve E) x) =
      algebraMap 𝒪[Breve E] (Breve E) (integerFrobenius E x) := by
  rw [Algebra.algebraMap_ofSubsemiring_apply, Algebra.algebraMap_ofSubsemiring_apply]
  exact (coe_integerFrobenius_apply x).symm

/-- **The Newton vector of an isocrystal over `Breve E`.** Let `π` be a uniformizer of the
nonarchimedean local field `E`. For every injective endomorphism `Φ` of a finite-dimensional
`Breve E`-vector space which is semilinear for the arithmetic Frobenius, exactly one Newton vector
is a tuple of Newton slopes of `Φ` with respect to `π`. -/
theorem existsUnique_isNewtonVector_hasNewtonSlopes {π : 𝒪[E]} (hπ : Irreducible π)
    {V : Type*} [AddCommGroup V] [Module (Breve E) V] [FiniteDimensional (Breve E) V]
    {Φ : V →ₛₗ[(frobenius E : Breve E →+* Breve E)] V} (hΦ : Function.Injective Φ) {n : ℕ}
    (hn : finrank (Breve E) V = n) :
    ∃! s : Fin n → ℚ, IsNewtonVector s ∧ Φ.HasNewtonSlopes (algebraMap E (Breve E) π) s := by
  have := breveIsDiscreteValuationRing E
  have := breveIsAdicComplete E
  obtain ⟨p, f, hp, _, hf, hφ⟩ := exists_residue_integerFrobenius_eq_pow E
  have : Fact p.Prime := ⟨hp⟩
  rw [← algebraMap_algebraMap_integer π]
  exact LinearMap.existsUnique_isNewtonVector_hasNewtonSlopes (O := 𝒪[Breve E])
    (φ := (integerFrobenius E : 𝒪[Breve E] →+* 𝒪[Breve E]))
    (σ := (frobenius E : Breve E →+* Breve E)) frobenius_algebraMap_integer hf hφ
    hπ.algebraMap_integer_breve (by simp) hΦ hn

/-- Each `σ`-conjugacy class has exactly one Newton vector, and each Newton vector occurs for
exactly one class. -/
private theorem exists_equiv_forall_mk_eq_iff {π : 𝒪[E]} (hπ : Irreducible π) (n : ℕ) :
    ∃ e : (GeneralLinearGroup.map (n := Fin n)
        (frobenius E : Breve E →+* Breve E)).TwistedConjClasses ≃
          {ν : Fin n → ℚ // IsNewtonVector ν},
      ∀ b ν, e (.mk _ b) = ν ↔
        ((b : Matrix (Fin n) (Fin n) (Breve E)).mulVecSemilinear
          (frobenius E : Breve E →+* Breve E)).HasNewtonSlopes (algebraMap E (Breve E) π)
            (ν : Fin n → ℚ) := by
  have := breveIsDiscreteValuationRing E
  have := breveIsAdicComplete E
  obtain ⟨p, f, hp, _, hf, hφ⟩ := exists_residue_integerFrobenius_eq_pow E
  have : Fact p.Prime := ⟨hp⟩
  rw [← algebraMap_algebraMap_integer π]
  exact ⟨_, fun b ν ↦ IsDiscreteValuationRing.newtonVectorEquiv_mk_eq_iff (O := 𝒪[Breve E])
    (φ := (integerFrobenius E : 𝒪[Breve E] →+* 𝒪[Breve E]))
    (σ := (frobenius E : Breve E →+* Breve E)) frobenius_algebraMap_integer hf hφ
    hπ.algebraMap_integer_breve (by simp)⟩

/-- **Classification of the `σ`-conjugacy classes in `GL_n(Breve E)` by Newton vectors.** Let `π` be
a uniformizer of the nonarchimedean local field `E`, and let `σ` be the arithmetic Frobenius of
`Breve E`. The `σ`-conjugacy classes in `GL_n(Breve E)`, which form Kottwitz's set `B(GL_n)`,
correspond to the Newton vectors of length `n`: the class of `b` corresponds to the decreasing tuple
of Newton slopes of `x ↦ b σ(x)` with respect to `π`
(`TauCeti.MaxUnramifiedCompletion.newtonVectorEquiv_mk_eq_iff`). -/
noncomputable def newtonVectorEquiv {π : 𝒪[E]} (hπ : Irreducible π) (n : ℕ) :
    (GeneralLinearGroup.map (n := Fin n)
      (frobenius E : Breve E →+* Breve E)).TwistedConjClasses ≃
        {ν : Fin n → ℚ // IsNewtonVector ν} :=
  (exists_equiv_forall_mk_eq_iff hπ n).choose

/-- The class of `b` corresponds to the Newton vector `ν` exactly when `ν` is a tuple of Newton
slopes of `x ↦ b σ(x)`. -/
theorem newtonVectorEquiv_mk_eq_iff {π : 𝒪[E]} (hπ : Irreducible π) {n : ℕ}
    {b : GL (Fin n) (Breve E)} {ν : {ν : Fin n → ℚ // IsNewtonVector ν}} :
    newtonVectorEquiv hπ n (.mk _ b) = ν ↔
      ((b : Matrix (Fin n) (Fin n) (Breve E)).mulVecSemilinear
        (frobenius E : Breve E →+* Breve E)).HasNewtonSlopes (algebraMap E (Breve E) π)
          (ν : Fin n → ℚ) :=
  (exists_equiv_forall_mk_eq_iff hπ n).choose_spec b ν

end TauCeti.MaxUnramifiedCompletion
