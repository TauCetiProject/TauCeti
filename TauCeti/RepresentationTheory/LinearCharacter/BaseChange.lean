/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Coinvariants
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.LinearCharacter.Eigenspace
public import TauCeti.RepresentationTheory.TorsionBy
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.Equalizer
import TauCeti.Algebra.Group.Hom.Lift
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.Algebra.Module.Torsion.Localization
import TauCeti.FieldTheory.IsAlgClosed.Factor
import TauCeti.LinearAlgebra.Eigenspace.BaseChange
import TauCeti.RepresentationTheory.BaseChange.Invariants
import TauCeti.RepresentationTheory.BaseChange.InvertibleOrder
import TauCeti.RepresentationTheory.Coinvariants.CharTwist
import TauCeti.RepresentationTheory.Subrepresentation.Quotient

/-!
# Base change of linear characters and their eigenspaces

The base change of the line `Representation.ofLinearCharacter χ` of a linear character
`χ : G →* Rˣ` to an `R`-algebra `A` is the line of the character `G →* Aˣ` obtained by mapping the
values of `χ` to `A`. Along a field extension it is again a line over a field, so it stays
irreducible.

For a representation `ρ` over a commutative ring `R`, a linear character `χ : G →* Rˣ` and an
`R`-algebra `A`, write `χ_A : G →* Aˣ` for the composite of `χ` with `Rˣ → Aˣ`. The `χ_A`-eigenspace
of `A ⊗[R] ρ` is the space of invariants of the scalar extension of the twist of `ρ` by `χ⁻¹`
(`Representation.charEigenspace_baseChange_eq_invariants_charTwist`), so the results on invariants
under scalar extension apply to eigenspaces: for a finitely generated group `G`, the rank of the
eigenspace is unchanged by an injective extension of domains, and, for a finite group `G` and a
lattice over a local ring in which `#G` is invertible, by any extension at all, in particular by
reduction to the residue field. If `A` is free over `R`, for instance for an extension of fields,
the `χ_A`-eigenspace is the scalar extension of the `χ`-eigenspace for every monoid `G` and every
module; over an algebraically closed field every character with a nonzero eigenspace after an
extension to a domain comes from one with values in the ground field.

A representation on a finitely generated module with torsion behaves differently: the eigenspace of
the reduction also sees the torsion. Let `V` be a finitely generated module over a principal ideal
domain `R`, let `O` be a local domain containing `R`, and let `k` be a field over `O`. If `#G` is
invertible in `O`, then for `χ : G →* Oˣ` with reduction `χ_k : G →* kˣ`

`dim_k (k ⊗[R] V)^{χ_k} = rank_O (O ⊗[R] V)^χ + dim_k (k ⊗[R] V_tors)^{χ_k}`,

which is `Representation.finrank_charEigenspace_baseChange_eq_add_torsion`. For `R = ℤ` and `k` of
characteristic `p` this compares the multiplicity of a character in a finitely generated abelian
group modulo `p` with its multiplicity in characteristic zero.

Dually, the linear forms `ψ` on `A ⊗[R] V` with `ψ (g • v) = χ_A g * ψ v`, on which `G` acts by
`χ_A⁻¹` in the dual representation, are the `R`-linear maps to `A` from the coinvariants of the
twist of `ρ` by `χ⁻¹` (`Representation.coinvariantsCharTwistInvHomEquiv`).

## Main results

* `Representation.isIrreducible_baseChange_ofLinearCharacter`: the base change of the line of a
  linear character to any field extension is irreducible.
* `Representation.nonempty_equiv_baseChange_ofLinearCharacter`: the base change to `A` of the line
  of `χ` is the line of `χ` with values mapped to `A`.
* `Representation.charEigenspace_baseChange_of_free`: eigenspaces commute with a free extension of
  scalars.
* `Representation.charEigenspace_baseChange_comp_eq_bot_iff`: an eigenspace vanishes after a free
  extension of scalars exactly when it vanishes before.
* `Representation.charEigenspace_baseChange_ne_bot_iff`: for a representation over an algebraically
  closed field `k`, the characters with a nonzero eigenspace after an extension to a domain are
  those of `k`.
* `Representation.finrank_charEigenspace_baseChange`: for a finitely generated group, the rank of an
  eigenspace is unchanged by an injective extension of domains;
  `Representation.finrank_charEigenspace_baseChange_tower` is the form for a tower `R → A → B` and a
  character with values in `A`.
* `Representation.finrank_charEigenspace_baseChange_of_isUnit`: the rank of an eigenspace of a
  lattice over a local ring in which `#G` is invertible is unchanged by any extension of scalars.
* `Representation.finrank_charEigenspace_baseChange_eq_of_isTorsion`: for a finitely
  generated group, over a domain containing `R`, an equivariant surjection with torsion kernel
  preserves the ranks of eigenspaces.
* `Representation.finrank_charEigenspace_baseChange_eq_add`,
  `Representation.finrank_charEigenspace_baseChange_eq_add_torsion`: the reduction formula with its
  torsion term, for an extension of a lattice by a torsion module and for a finitely generated
  module over a principal ideal domain.
* `Representation.coinvariantsCharTwistInvHomEquiv`: the universal property of twisted coinvariants,
  in terms of eigenvectors of the dual representation.
-/

public section

open Module TensorProduct

namespace Representation

/-- The base change of the line of a linear character to any field extension is still a line,
hence irreducible. -/
instance isIrreducible_baseChange_ofLinearCharacter {G k L : Type*} [Monoid G] [Field k] [Field L]
    [Algebra k L] (χ : G →* kˣ) :
    ((ofLinearCharacter χ).baseChange L).IsIrreducible :=
  isIrreducible_of_finrank_eq_one _ (by simp)

/-- The base change to an `R`-algebra `A` of the line of a linear character `χ : G →* Rˣ` is the
line of the character `G →* Aˣ` obtained by mapping the values of `χ` to `A`. In particular it is
the trivial representation when all values of `χ` map to `1`, by
`Representation.ofLinearCharacter_one`. -/
theorem nonempty_equiv_baseChange_ofLinearCharacter {G R A : Type*} [Monoid G] [CommRing R]
    [CommRing A] [Algebra R A] (χ : G →* Rˣ) :
    Nonempty (((ofLinearCharacter χ).baseChange A).Equiv
      (ofLinearCharacter ((Units.map (algebraMap R A : R →* A)).comp χ))) :=
  ⟨.mk (TensorProduct.AlgebraTensorModule.rid R A A) fun g ↦ by
    ext
    simp [baseChange_apply, Algebra.smul_def]⟩

section Eigenspace

variable {G R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Extension of scalars commutes with twisting by a linear character. -/
theorem baseChange_charTwist (A : Type*) [CommRing A] [Algebra R A] [Monoid G] (χ : G →* Rˣ)
    (ρ : Representation R G V) :
    (charTwist χ ρ).baseChange A =
      charTwist ((Units.map (algebraMap R A : R →* A)).comp χ) (ρ.baseChange A) :=
  MonoidHom.ext fun g ↦ by
    simp only [baseChange_apply, charTwist_apply, LinearMap.baseChange_smul, MonoidHom.comp_apply,
      Units.coe_map, MonoidHom.coe_ofClass, algebraMap_smul]

section Monoid

variable [Monoid G] {A : Type*} [CommRing A] [Algebra R A]

/-- **Eigenspaces commute with free extension of scalars.** The monoid and the module are
arbitrary. -/
theorem charEigenspace_baseChange_of_free [Module.Free R A] (ρ : Representation R G V)
    (χ : G →* Rˣ) :
    (ρ.baseChange A).charEigenspace ((Units.map (algebraMap R A : R →* A)).comp χ) =
      (ρ.charEigenspace χ).baseChange A := by
  ext w
  rw [mem_baseChange_iff_fixed_of_free (charTwist χ⁻¹ ρ) _ fun v ↦ by
    rw [mem_charEigenspace_iff_inv_smul]; simp]
  rw [mem_charEigenspace_iff_inv_smul, baseChange_charTwist]
  simp

/-- The eigenspace of a character `χ` vanishes after a free extension of scalars to a nontrivial
ring exactly when it vanishes before. -/
@[simp]
theorem charEigenspace_baseChange_comp_eq_bot_iff [Module.Free R A] [Nontrivial A]
    (ρ : Representation R G V) (χ : G →* Rˣ) :
    (ρ.baseChange A).charEigenspace ((Units.map (algebraMap R A : R →* A)).comp χ) = ⊥ ↔
      ρ.charEigenspace χ = ⊥ := by
  rw [charEigenspace_baseChange_of_free, ← Submodule.baseChange_bot, Submodule.baseChange_inj]

/-- **The characters occurring after an extension of an algebraically closed field.** For a
representation `ρ` over an algebraically closed field `k` and a domain `L` over `k`, a character
`G →* Lˣ` has a nonzero eigenspace in `L ⊗[k] ρ` exactly when its values lie in `k` and it has a
nonzero eigenspace in `ρ`. -/
theorem charEigenspace_baseChange_ne_bot_iff {k L W : Type*} [Field k] [IsAlgClosed k]
    [CommRing L] [IsDomain L] [Algebra k L] [AddCommGroup W] [Module k W]
    (ρ : Representation k G W) (χ : G →* Lˣ) :
    (ρ.baseChange L).charEigenspace χ ≠ ⊥ ↔
      ∃ χ₀ : G →* kˣ, (Units.map (algebraMap k L : k →* L)).comp χ₀ = χ ∧
        ρ.charEigenspace χ₀ ≠ ⊥ := by
  have hinj : Function.Injective (Units.map (algebraMap k L : k →* L)) :=
    Units.map_injective (algebraMap k L).injective
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    rw [mem_charEigenspace_iff] at hx
    -- Each value `χ g` is an eigenvalue, hence algebraic over `k`, hence in `k`.
    obtain ⟨χ₀, hχ₀, -⟩ := (χ.existsUnique_comp_eq_iff_of_injective _ hinj).2 fun g ↦ by
      have hg : End.HasEigenvalue ((ρ g).baseChange L) (χ g : L) :=
        End.hasEigenvalue_of_hasEigenvector (End.hasEigenvector_iff.2
          ⟨End.mem_eigenspace_iff.2 (by rw [← baseChange_apply, hx]), hx0⟩)
      exact (TauCeti.mem_range_iff_exists_units_map_eq (algebraMap k L) (χ g)).1
        (TauCeti.IsAlgClosed.isIntegral_iff_mem_range.1 hg.isAlgebraic_of_baseChange.isIntegral)
    subst hχ₀
    exact ⟨χ₀, rfl, (charEigenspace_baseChange_comp_eq_bot_iff ρ χ₀).not.1 h⟩
  · rintro ⟨χ₀, rfl, h⟩
    exact (charEigenspace_baseChange_comp_eq_bot_iff ρ χ₀).not.2 h

end Monoid

variable [Group G] {A : Type*} [CommRing A] [Algebra R A]

/-- **Linear maps from twisted coinvariants are dual eigenvectors.** For a representation `ρ` of `G`
on an `R`-module `V`, a character `χ` and an `R`-algebra `A`, the linear maps from the coinvariants
of the twist of `ρ` by `χ⁻¹` to `A` are the linear forms `ψ` on `A ⊗ V` with
`ψ (g • v) = χ g * ψ v`. These are the eigenvectors of the dual of `A ⊗ V` for the character
`χ⁻¹`. -/
noncomputable def coinvariantsCharTwistInvHomEquiv (A : Type*) [CommRing A] [Algebra R A]
    (ρ : Representation R G V) (χ : G →* Rˣ) :
    ((charTwist χ⁻¹ ρ).Coinvariants →ₗ[R] A) ≃ₗ[A]
      (ρ.baseChange A).dual.charEigenspace
        ((Units.map (algebraMap R A : R →* A)).comp χ)⁻¹ where
  toFun f := ⟨(f ∘ₗ Coinvariants.mk _).liftBaseChange A, by
    refine (mem_charEigenspace_dual_iff _ _).2 fun g v ↦ ?_
    induction v using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy, mul_add]
    | tmul a v =>
      have h : Coinvariants.mk (charTwist χ⁻¹ ρ) (ρ g v) =
          (χ g : R) • Coinvariants.mk (charTwist χ⁻¹ ρ) v := by
        rw [← map_smul]
        exact (Coinvariants.mk_eq_iff _).2 (apply_sub_smul_mem_coinvariantsKer_charTwist_inv g v)
      simp [h, Algebra.smul_def, mul_left_comm]⟩
  map_add' f g := Subtype.ext <| by ext; simp
  map_smul' a f := Subtype.ext <| by ext; simp
  invFun ψ := Coinvariants.lift _ ((LinearMap.liftBaseChangeEquiv A).symm ψ.val) fun g ↦
    LinearMap.ext fun v ↦ by
      have h := (mem_charEigenspace_dual_iff _ _).1 ψ.property g ((1 : A) ⊗ₜ v)
      rw [baseChange_apply, LinearMap.baseChange_tmul] at h
      simp [h, Algebra.smul_def, ← mul_assoc, ← map_mul]
  left_inv f := by ext; simp
  right_inv ψ := Subtype.ext <| by ext; simp

@[simp]
theorem coe_coinvariantsCharTwistInvHomEquiv_tmul {ρ : Representation R G V} {χ : G →* Rˣ}
    (f : (charTwist χ⁻¹ ρ).Coinvariants →ₗ[R] A) (a : A) (v : V) :
    (coinvariantsCharTwistInvHomEquiv A ρ χ f : Dual A (A ⊗[R] V)) (a ⊗ₜ v) =
      a * f (Coinvariants.mk _ v) := by
  simp [coinvariantsCharTwistInvHomEquiv]

@[simp]
theorem coinvariantsCharTwistInvHomEquiv_symm_apply_mk {ρ : Representation R G V} {χ : G →* Rˣ}
    (ψ : (ρ.baseChange A).dual.charEigenspace
      ((Units.map (algebraMap R A : R →* A)).comp χ)⁻¹) (v : V) :
    (coinvariantsCharTwistInvHomEquiv A ρ χ).symm ψ (Coinvariants.mk _ v) =
      (ψ : Dual A (A ⊗[R] V)) (1 ⊗ₜ v) := by
  simp [coinvariantsCharTwistInvHomEquiv]

/-- The eigenspace, for the extension of a character `χ`, of an extension of scalars of `ρ` is the
space of invariants of the extension of scalars of the twist of `ρ` by `χ⁻¹`. -/
theorem charEigenspace_baseChange_eq_invariants_charTwist (ρ : Representation R G V) (χ : G →* Rˣ) :
    (ρ.baseChange A).charEigenspace ((Units.map (algebraMap R A : R →* A)).comp χ) =
      ((charTwist χ⁻¹ ρ).baseChange A).invariants := by
  rw [charEigenspace_eq_invariants_charTwist, baseChange_charTwist, MonoidHom.comp_inv]

/-- **The rank of an eigenspace does not depend on the domain of scalars.** For an injective
extension `R → A` of domains and a representation `ρ` of a finitely generated group over `R`, the
`χ`-eigenspaces of `ρ` and of `A ⊗[R] ρ` have the same rank. -/
theorem finrank_charEigenspace_baseChange [Monoid.FG G] [IsDomain A] [FaithfulSMul R A]
    (ρ : Representation R G V) (χ : G →* Rˣ) :
    finrank A ((ρ.baseChange A).charEigenspace
        ((Units.map (algebraMap R A : R →* A)).comp χ)) =
      finrank R (ρ.charEigenspace χ) := by
  rw [charEigenspace_baseChange_eq_invariants_charTwist, finrank_invariants_baseChange_of_fg,
    charEigenspace_eq_invariants_charTwist]

/-- **The rank of an eigenspace of a lattice is unchanged by reduction.** Let `ρ` be a
representation of a finite group `G` on a finite free module over a local ring `R` in which `#G` is
invertible. For every nontrivial `R`-algebra `A`, such as the residue field, the `χ`-eigenspaces of
`ρ` and of `A ⊗[R] ρ` have the same rank. -/
theorem finrank_charEigenspace_baseChange_of_isUnit [Finite G] [IsLocalRing R] [Module.Free R V]
    [Module.Finite R V] [Nontrivial A] (hG : IsUnit (Nat.card G : R)) (ρ : Representation R G V)
    (χ : G →* Rˣ) :
    finrank A ((ρ.baseChange A).charEigenspace
        ((Units.map (algebraMap R A : R →* A)).comp χ)) =
      finrank R (ρ.charEigenspace χ) := by
  rw [charEigenspace_baseChange_eq_invariants_charTwist, finrank_invariants_baseChange_of_isUnit hG,
    charEigenspace_eq_invariants_charTwist]

/-- **Ranks of eigenspaces in a tower.** Let `R → A → B` be a tower of commutative rings with `A`
and `B` domains and `A → B` injective, and let `ρ` be a representation over `R` of a finitely
generated group. For a character `χ` with values in `A`, the `χ`-eigenspaces of `A ⊗[R] ρ` and
`B ⊗[R] ρ` have the same rank. Nothing is asked of `R → A`. -/
theorem finrank_charEigenspace_baseChange_tower [Monoid.FG G] {B : Type*} [CommRing B] [IsDomain B]
    [Algebra A B] [Algebra R B] [IsScalarTower R A B] [FaithfulSMul A B]
    (ρ : Representation R G V) (χ : G →* Aˣ) :
    finrank B ((ρ.baseChange B).charEigenspace
        ((Units.map (algebraMap A B : A →* B)).comp χ)) =
      finrank A ((ρ.baseChange A).charEigenspace χ) := by
  rw [← finrank_charEigenspace_baseChange (A := B) (ρ.baseChange A),
    ((baseChangeTowerEquiv (B := B) (A := A) ρ).charEigenspaceEquiv _).finrank_eq]

end Eigenspace

section Torsion

variable {G R T V W : Type*} [Group G] [CommRing R] [AddCommGroup T] [Module R T]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] {τ : Representation R G T}
  {ρ : Representation R G V} {σ : Representation R G W}

/-- **Torsion does not contribute to multiplicities over a domain.** If `T → V → W → 0` is an exact
sequence of representations of a finitely generated group `G` over `R` with `T` torsion, then over
every domain `A` containing `R` the `χ`-eigenspaces of `A ⊗[R] V` and `A ⊗[R] W` have the same
rank. -/
theorem finrank_charEigenspace_baseChange_eq_of_isTorsion [Monoid.FG G] {f : IntertwiningMap τ ρ}
    {g : IntertwiningMap ρ σ} (hg : Function.Surjective g) (h : Function.Exact f g)
    (hT : Module.IsTorsion R T) {A : Type*} [CommRing A] [IsDomain A] [Algebra R A]
    [FaithfulSMul R A] (χ : G →* Aˣ) :
    finrank A ((ρ.baseChange A).charEigenspace χ) =
      finrank A ((σ.baseChange A).charEigenspace χ) := by
  let E := FractionRing A
  have : FaithfulSMul R E := .trans R A E
  have : Nontrivial R := (algebraMap R A).domain_nontrivial
  have : Subsingleton (E ⊗[R] T) := Module.IsTorsion'.subsingleton_tensorProduct
    (S := nonZeroDivisors R) (fun r hr ↦ IsUnit.mk0 _ <| (map_ne_zero_iff _
      (FaithfulSMul.algebraMap_injective R E)).2 <| nonZeroDivisors.ne_zero hr) hT
  -- over the fraction field the torsion disappears, so `g` becomes an equivalence
  have hinj : Function.Injective (g.baseChange E) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    obtain ⟨y, rfl⟩ := (IntertwiningMap.baseChange_exact h hg E x).1 hx
    rw [Subsingleton.elim y 0, map_zero]
  let e := (g.baseChange E).ofBijective ⟨hinj, IntertwiningMap.baseChange_surjective hg E⟩
  rw [← finrank_charEigenspace_baseChange_tower (B := E) ρ,
    ← finrank_charEigenspace_baseChange_tower (B := E) σ,
    (e.charEigenspaceEquiv _).finrank_eq]

variable [Finite G] {O k : Type*} [CommRing O] [IsDomain O] [IsLocalRing O] [Algebra R O]
  [FaithfulSMul R O] [Field k] [Algebra R k] [Algebra O k] [IsScalarTower R O k]

/-- **Reduction of multiplicities, with the torsion term.** Let `0 → T → V → W → 0` be an exact
sequence of representations over `R` of a finite group `G`, with `V` finitely generated, `T` torsion
and `W` free. Let `O` be a local domain containing `R` in which `#G` is invertible and `k` a field
over `O`. For a character `χ : G →* Oˣ` with reduction `χ_k`, the dimension of the `χ_k`-eigenspace
of `k ⊗[R] V` is the rank of the `χ`-eigenspace of `O ⊗[R] V` plus the dimension of the
`χ_k`-eigenspace of `k ⊗[R] T`. -/
theorem finrank_charEigenspace_baseChange_eq_add [Module.Finite R V] [Module.Free R W]
    {f : IntertwiningMap τ ρ} {g : IntertwiningMap ρ σ} (hf : Function.Injective f)
    (hg : Function.Surjective g) (h : Function.Exact f g) (hT : Module.IsTorsion R T)
    (hG : IsUnit (Nat.card G : O)) (χ : G →* Oˣ) :
    finrank k ((ρ.baseChange k).charEigenspace
        ((Units.map (algebraMap O k : O →* k)).comp χ)) =
      finrank O ((ρ.baseChange O).charEigenspace χ) +
        finrank k ((τ.baseChange k).charEigenspace
          ((Units.map (algebraMap O k : O →* k)).comp χ)) := by
  have : Module.Finite R W := .of_surjective g.toLinearMap hg
  have hinj : Function.Injective (f.baseChange k) := by
    simpa only [IntertwiningMap.coe_baseChange, LinearMap.baseChange_eq_lTensor] using
      LinearMap.lTensor_injective_of_exact_of_flat g.toLinearMap hg f.toLinearMap hf h k
  -- the free quotient `W` has the same multiplicity over `k` as `V` has over `O`
  have hW : finrank k ((σ.baseChange k).charEigenspace
        ((Units.map (algebraMap O k : O →* k)).comp χ)) =
      finrank O ((ρ.baseChange O).charEigenspace χ) := by
    rw [finrank_charEigenspace_baseChange_eq_of_isTorsion hg h hT,
      ← finrank_charEigenspace_baseChange_of_isUnit (A := k) hG,
      ((baseChangeTowerEquiv (B := k) (A := O) σ).charEigenspaceEquiv _).finrank_eq]
  -- over `k` the multiplicity is additive in the exact sequence, as `#G` is invertible
  rw [IntertwiningMap.finrank_charEigenspace_eq_add _ (by simpa using hG.map (algebraMap O k))
      hinj (IntertwiningMap.baseChange_surjective hg k)
      (IntertwiningMap.baseChange_exact h hg k), hW, add_comm]

/-- **Reduction of multiplicities for a finitely generated module over a principal ideal domain.**
Let `ρ` be a representation of a finite group `G` on a finitely generated module `V` over a
principal ideal domain `R`. Let `O` be a local domain containing `R` in which `#G` is invertible
and `k` a field over `O`. For a character `χ : G →* Oˣ` with reduction `χ_k`, the dimension of the
`χ_k`-eigenspace of `k ⊗[R] V` is the rank of the `χ`-eigenspace of `O ⊗[R] V` plus the
contribution of the torsion submodule of `V`. -/
theorem finrank_charEigenspace_baseChange_eq_add_torsion [IsPrincipalIdealRing R]
    [Module.Finite R V] (ρ : Representation R G V) (hG : IsUnit (Nat.card G : O)) (χ : G →* Oˣ) :
    finrank k ((ρ.baseChange k).charEigenspace
        ((Units.map (algebraMap O k : O →* k)).comp χ)) =
      finrank O ((ρ.baseChange O).charEigenspace χ) +
        finrank k ((ρ.torsionSubrepresentation.toRepresentation.baseChange k).charEigenspace
          ((Units.map (algebraMap O k : O →* k)).comp χ)) := by
  have : IsDomain R := .of_faithfulSMul R O
  have : Module.IsTorsionFree R (V ⧸ ρ.torsionSubrepresentation.toSubmodule) := by
    rw [toSubmodule_torsionSubrepresentation]
    infer_instance
  have : Module.Free R (V ⧸ ρ.torsionSubrepresentation.toSubmodule) :=
    Module.free_of_finite_type_torsion_free'
  refine finrank_charEigenspace_baseChange_eq_add
    ρ.torsionSubrepresentation.subtype_injective ρ.torsionSubrepresentation.mkQ_surjective
    ρ.torsionSubrepresentation.exact_subtype_mkQ ?_ hG χ
  rw [toSubmodule_torsionSubrepresentation]
  exact Submodule.torsion_isTorsion

end Torsion

end Representation
