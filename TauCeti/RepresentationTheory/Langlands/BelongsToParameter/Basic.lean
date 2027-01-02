/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Comparison
public import TauCeti.LinearAlgebra.Eigenspace.EquivariantBlock.Basic

/-!
# Hecke modules that belong to a Langlands parameter

Let `Q` act on a group functor `N` over a commutative ring `K`, and let `q : Γ →* Q` be a
homomorphism of groups. The invariant word algebra of `Γ` and `N` is meant to model the algebra of
excursion operators of V. Lafforgue, but the identification with that algebra is not proved. Let
`ρ` be any action of the invariant word algebra on a module `V` over a `K`-algebra `H` by `H`-linear
endomorphisms. The operators `ρ a` play the role of the excursion operators, and we call them so. In
the intended example `V` is the space of cusp forms of level `U`, and `H` is the full Hecke algebra
of level `U`.

A crossed cocycle `c` of `Γ` with values in `N(K)`, that is, a homomorphism `Γ → N(K) ⋊ Q` over `Q`,
gives a character of the invariant word algebra, by evaluation. An `H`-module `M`, for example
the `U`-invariants of an irreducible representation, *belongs to* the parameter `c` if there is a
nonzero `H`-linear map from `M` to the generalized character space of `V` for this character.

This is a relation between Hecke modules and parameters. It uses the action of the full algebra `H`,
and so it is stronger than equality of the eigenvalues of the Hecke operators at the good places.
The equality of eigenvalues is a consequence if `K` is a domain and `V` is torsion-free over `K`:
if an element `z` of `H` acts on `V` as the excursion operator of an invariant function `f` and a
tuple `γ`, then `z` can act on `M` only by the scalar `f(c(γ))`
(`TauCeti.InvariantWordAlgebra.BelongsTo.val_eq`). For an operator at an unramified place, `γ` is a
Frobenius element.

## Main definitions

* `TauCeti.InvariantWordAlgebra.BelongsTo`: the relation that an `H`-module belongs to a parameter.

## Main results

* `TauCeti.InvariantWordAlgebra.maxGenCharSubmodule_evalCocycle_le_maxGenEigenspace`: the parameter
  gives the generalized eigenvalues of the Hecke operators on its generalized character space.
* `TauCeti.InvariantWordAlgebra.belongsTo_iff_exists_injective`: a simple module belongs to a
  parameter if and only if it embeds in the generalized character space.
* `TauCeti.InvariantWordAlgebra.belongsTo_smul_iff`: the relation depends only on the gauge orbit of
  the parameter, that is, on its conjugacy class under `N(K)`.
* `TauCeti.InvariantWordAlgebra.BelongsTo.comp_eq` and
  `TauCeti.InvariantWordAlgebra.BelongsTo.val_eq`: if `K` is a domain and `V` is torsion-free over
  `K`, then the parameter determines the Hecke eigenvalues.
* `TauCeti.InvariantWordAlgebra.exists_belongsTo`: let `K` be a field. If each occurring character
  comes from a parameter, then each module `M` with a nonzero map to `V` belongs to a parameter,
  provided that the space of these maps has finite dimension and the excursion operators act
  triangularizably on it. The second condition holds if `K` is algebraically closed
  (`TauCeti.InvariantWordAlgebra.exists_belongsTo_of_isAlgClosed`).

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), 719–891.
* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, <https://arxiv.org/abs/2311.15300>, Definition 3.7.
-/

public section

open CategoryTheory

universe u v w b

namespace TauCeti.InvariantWordAlgebra

variable {Q : Type v} [Group Q] {Γ : Type w} [Group Γ] {q : Γ →* Q} {H V M : Type*} [Ring H]
  [AddCommGroup V] [Module H V] [AddCommGroup M] [Module H M]

section CommRing

variable {K : Type u} [CommRing K] {N : CommAlgCat.{u} K ⥤ GrpCat.{b}}
  {φ : ∀ R, Q →* MulAut (N.obj R)}
  {hφ : ∀ ⦃R T : CommAlgCat.{u} K⦄ (a : R ⟶ T) (q : Q) (n : N.obj R),
    N.map a (φ R q n) = φ T q (N.map a n)}
  [Algebra K H] [Module K V] [IsScalarTower K H V]
  (ρ : InvariantWordAlgebra N φ hφ q →ₐ[K] Module.End H V)

/-- **The parameter gives the generalized Hecke eigenvalues.** If the element `z` of `H` acts on `V`
as the excursion operator of the invariant function `f` and the tuple `γ`, then the block of `V` for
the parameter `c` lies in the generalized eigenspace of `z` for the value of `f` at the tuple of the
elements `c (γ i)`. -/
theorem maxGenCharSubmodule_evalCocycle_le_maxGenEigenspace
    (c : CrossedCocycle ((φ (.of K K)).comp q)) {n : ℕ} {γ : Fin n → Γ} {f : invariants N φ hφ n}
    {z : H} (hz : ∀ v : V, z • v = ρ (ι N φ hφ q γ f) v) :
    (ρ.maxGenCharSubmodule (evalCocycle c)).restrictScalars K ≤
      (Algebra.lsmul K K V z).maxGenEigenspace (f.val (.of K K) (c.toSemidirectHom ∘ γ)) := by
  rw [← evalCocycle_ι]
  exact ρ.maxGenCharSubmodule_le_maxGenEigenspace hz _

/-- The `H`-module `M` **belongs to** the parameter `c`: there is a nonzero `H`-linear map from `M`
to the generalized character space of `V` for the evaluation of the invariant word algebra at
`c`. -/
def BelongsTo (c : CrossedCocycle ((φ (.of K K)).comp q)) (M : Type*) [AddCommGroup M]
    [Module H M] : Prop :=
  ρ.OccursAt (evalCocycle c) M

variable {ρ} {c : CrossedCocycle ((φ (.of K K)).comp q)}

/-- `M` belongs to `c` if it occurs in the block for the evaluation at `c`. -/
theorem belongsTo_iff_occursAt : BelongsTo ρ c M ↔ ρ.OccursAt (evalCocycle c) M :=
  (Iff.rfl)

/-- A simple `H`-module belongs to `c` if and only if it embeds in the generalized character space
for the evaluation at `c`. -/
theorem belongsTo_iff_exists_injective [IsSimpleModule H M] :
    BelongsTo ρ c M ↔ ∃ f : M →ₗ[H] V, Function.Injective f ∧
      LinearMap.range f ≤ ρ.maxGenCharSubmodule (evalCocycle c) :=
  AlgHom.occursAt_iff_exists_injective

/-- Gauge equivalent parameters have the same modules that belong to them. -/
@[simp]
theorem belongsTo_smul_iff (g : N.obj (.of K K)) : BelongsTo ρ (g • c) M ↔ BelongsTo ρ c M := by
  rw [belongsTo_iff_occursAt, evalCocycle_smul, belongsTo_iff_occursAt]

/-- **The parameter determines the Hecke character.** Let `T` be an algebra of Hecke operators, such
as the spherical Hecke algebra away from the ramified places. Suppose that each `t` in `T` acts on
`V` as the excursion operator `e t`, and that `T` acts on `M` by the character `ω`. If `M` belongs
to `c`, then `ω` is the evaluation of `e` at `c`. -/
theorem BelongsTo.comp_eq [IsDomain K] [Module.IsTorsionFree K V] (h : BelongsTo ρ c M)
    {T : Type*} [Semiring T] [Algebra K T] {i : T → H}
    {e : T →ₐ[K] InvariantWordAlgebra N φ hφ q} {ω : T →ₐ[K] K}
    (hV : ∀ t (v : V), i t • v = ρ (e t) v)
    (hM : ∀ t (m : M), i t • m = algebraMap K H (ω t) • m) : (evalCocycle c).comp e = ω :=
  AlgHom.ext fun t ↦ AlgHom.OccursAt.apply_eq h (hV t) (hM t)

/-- Let `M` belong to `c`. If the element `z` of `H` acts on `V` as the excursion operator of the
invariant function `f` and the tuple `γ`, and on `M` as the scalar `μ`, then `μ` is the value of `f`
at the tuple of the elements `c (γ i)`. -/
theorem BelongsTo.val_eq [IsDomain K] [Module.IsTorsionFree K V] (h : BelongsTo ρ c M)
    {n : ℕ} {γ : Fin n → Γ} {f : invariants N φ hφ n} {z : H} {μ : K}
    (hV : ∀ v : V, z • v = ρ (ι N φ hφ q γ f) v)
    (hM : ∀ m : M, z • m = algebraMap K H μ • m) :
    f.val (.of K K) (c.toSemidirectHom ∘ γ) = μ := by
  rw [← evalCocycle_ι]
  exact AlgHom.OccursAt.apply_eq h hV hM

/-- If `M` has multiplicity at most one in `V`, then all parameters to which `M` belongs have the
same evaluation. -/
theorem BelongsTo.evalCocycle_eq_of_rank_le_one [IsDomain K]
    [Module.IsTorsionFree K V] (hM : Module.rank K (M →ₗ[H] V) ≤ 1)
    {c' : CrossedCocycle ((φ (.of K K)).comp q)} (h : BelongsTo ρ c M) (h' : BelongsTo ρ c' M) :
    evalCocycle (hφ := hφ) c = evalCocycle c' :=
  AlgHom.OccursAt.eq_of_rank_le_one hM h h'

end CommRing

section Field

variable {K : Type u} [Field K] {N : CommAlgCat.{u} K ⥤ GrpCat.{b}}
  {φ : ∀ R, Q →* MulAut (N.obj R)}
  {hφ : ∀ ⦃R T : CommAlgCat.{u} K⦄ (a : R ⟶ T) (q : Q) (n : N.obj R),
    N.map a (φ R q n) = φ T q (N.map a n)}
  [Algebra K H] [Module K V] [IsScalarTower K H V]
  {ρ : InvariantWordAlgebra N φ hφ q →ₐ[K] Module.End H V}

/-- Suppose that each character of the invariant word algebra with a nonzero block in `V` is the
evaluation at a parameter. Let `M` be an `H`-module with a nonzero multiplicity space of finite
dimension, on which the invariant word algebra acts by triangularizable operators. Then `M` belongs
to at least one parameter. -/
theorem exists_belongsTo [FiniteDimensional K (M →ₗ[H] V)] [Nontrivial (M →ₗ[H] V)]
    (hρ : ∀ χ : InvariantWordAlgebra N φ hφ q →ₐ[K] K, ρ.maxGenCharSubmodule χ ≠ ⊥ →
      ∃ c : CrossedCocycle ((φ (.of K K)).comp q), evalCocycle c = χ)
    (htri : ∀ a, ⨆ μ, (Algebra.lsmul K K (M →ₗ[H] V) (ρ a)).maxGenEigenspace μ = ⊤) :
    ∃ c : CrossedCocycle ((φ (.of K K)).comp q), BelongsTo ρ c M := by
  obtain ⟨χ, h⟩ := AlgHom.exists_occursAt (fun a b ↦ (Commute.all a b).map ρ) htri
  obtain ⟨c, rfl⟩ := hρ χ h.maxGenCharSubmodule_ne_bot
  exact ⟨c, h⟩

variable (M) in
/-- Let `K` be algebraically closed, and suppose that each character of the invariant word algebra
with a nonzero block in `V` is the evaluation at a parameter. Then each `H`-module with a nonzero
multiplicity space of finite dimension belongs to at least one parameter. -/
theorem exists_belongsTo_of_isAlgClosed [IsAlgClosed K] [FiniteDimensional K (M →ₗ[H] V)]
    [Nontrivial (M →ₗ[H] V)]
    (hρ : ∀ χ : InvariantWordAlgebra N φ hφ q →ₐ[K] K, ρ.maxGenCharSubmodule χ ≠ ⊥ →
      ∃ c : CrossedCocycle ((φ (.of K K)).comp q), evalCocycle c = χ) :
    ∃ c : CrossedCocycle ((φ (.of K K)).comp q), BelongsTo ρ c M :=
  exists_belongsTo hρ fun _ ↦ Module.End.iSup_maxGenEigenspace_eq_top _

end Field

end TauCeti.InvariantWordAlgebra
