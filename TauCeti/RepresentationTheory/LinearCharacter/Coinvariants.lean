/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.EigenQuotient
public import TauCeti.RepresentationTheory.LinearCharacter.Eigenspace
import TauCeti.Algebra.CharP.Unipotent

/-!
# Character coinvariants

Let `δ` be a representation of a commutative monoid `A` on an `R`-module `M`, let `O` be a
commutative `R`-algebra and let `θ : A →* O` be a character. The **`θ`-coinvariants** of `δ` are

`M_θ = O ⊗_{R[A]} M`,

where `R[A]` acts on `O` through the evaluation `R[A] → O`, `a ↦ θ(a)`. This is the universal
`O`-module with an `R`-linear map from `M` through which each `a : A` acts as the scalar `θ(a)`.
It is the quotient counterpart of the eigensubmodule `Representation.charEigenspace`.

The point of the tensor product is that it is well behaved when the order of `A` is not invertible,
where eigensubmodules are not. If `M` is free over `R[A]`, then `M_θ` is free over `O` of the same
rank for *every* `θ`. Its formation commutes with every extension `O → k` of the coefficients, so
two characters with the same composite `A → O → k` have the same reduction `k ⊗[O] M_θ`. If `A` is
a finite commutative group whose order is a unit in `O`, and `θ` takes values in `Oˣ`, then `M_θ` is
the `θ`-eigensubmodule of `O ⊗[R] M`. More generally, for such `A` and `O`, if `θ` takes values in
an `R`-algebra `S` over which `O` is an algebra, and `χ : A →* Oˣ` is the image of `θ`, then
`O ⊗[S] M_θ` is the `χ`-eigensubmodule of `O ⊗[R] M`.

If a monoid `G` acts on `M` through a representation `ρ` commuting with `δ`, it acts on `M_θ`, and
all these comparisons are `G`-equivariant. The basic example is the integral cohomology of a cyclic
cover of curves, with `A` the deck group and `G` a Galois group fixing `A`: if it is free over
`ℤ_ℓ[A]`, each character `θ` of `A` gives a `G`-stable lattice `M_θ` of the same rank. Characters
that agree modulo the maximal ideal then give lattices with isomorphic reductions, including at
primes `ℓ` dividing the order of `A`.

As an `O`-linear representation of `G`, `M_θ` is an eigenquotient in the sense of
`TauCeti.IsEigenQuotient`, for the operators `δ a` and the eigenvalues `θ a`
(`Representation.isEigenQuotient_charCoinvariantsRep`). That universal property holds for arbitrary
operators; freeness and the rank come from the group algebra.

## Main definitions

* `Representation.CharCoinvariants δ θ`: the `θ`-coinvariants `M_θ`, with the canonical map
  `Representation.CharCoinvariants.mk`, the universal property
  `Representation.CharCoinvariants.lift` and functoriality `Representation.CharCoinvariants.map`.
* `Representation.CharCoinvariants.basis`: the `O`-basis of `M_θ` given by an `R[A]`-basis of `M`.
* `Representation.charCoinvariantsRep`: the action on `M_θ` of a representation commuting with `δ`.
* `Representation.charCoinvariantsBaseChangeEquiv`: `k ⊗[O] M_θ` is the module of coinvariants for
  the composite of `θ` with `O → k`.
* `Representation.charCoinvariantsResidualEquiv`: characters with the same composite to `k` have
  isomorphic `k ⊗[O] M_θ`.
* `Representation.charCoinvariantsResidualEquivOfPowEqOne`: for a reduced `k` of exponential
  characteristic `p`, multiplying `θ` by a character of `p`-power order does not change
  `k ⊗[O] M_θ`.
* `Representation.charEigenspaceEquivCharCoinvariants`,
  `Representation.charEigenspaceRepEquivCharCoinvariantsRep`: when `A` is a finite commutative group
  whose order is a unit in `O` and `θ` takes values in `Oˣ`, the projection identifies the
  `θ`-eigensubmodule of `O ⊗[R] M` with `M_θ`, compatibly with `G`.
* `Representation.baseChangeCharCoinvariantsRepEquivCharEigenspaceRep`: when `A` is a finite
  commutative group whose order is a unit in `O` and `θ` takes values in `S` with image `χ` in `Oˣ`,
  `O ⊗[S] M_θ` is the `χ`-eigensubmodule of `O ⊗[R] M`, compatibly with `G`.

## Main results

* `Representation.CharCoinvariants.finrank_eq`: for `O` nontrivial and `M` free over `R[A]`,
  the rank of `M_θ` over `O` is the rank of `M` over `R[A]`.
* `Representation.isEigenQuotient_charCoinvariantsRep`: `M_θ` is the universal eigenquotient.

## References

* OpenAI, [*Modularity of elliptic curves over imaginary quadratic fields*](
  https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Modularity-of-elliptic-curves-over-imaginary-quadratic-fields-October-4-2026/paper.pdf),
  Lemma 5.3, where `M` is the integral cohomology of a cyclic cover, and Corollary 5.4, for
  characters differing by a factor of prime order.
-/

public section

open TensorProduct
open scoped MonoidAlgebra

namespace Representation

noncomputable section

variable {R A M N P O : Type*} [CommSemiring R] [CommMonoid A]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]
  [CommSemiring O] [Algebra R O]

/-- The `R[A]`-algebra structure on `O` given by the evaluation `R[A] → O` at a character `θ`. -/
private abbrev charAlgebra (R : Type*) [CommSemiring R] [Algebra R O] (θ : A →* O) :
    Algebra R[A] O :=
  (MonoidAlgebra.lift R O A θ).toRingHom.toAlgebra

/-- An action on `O` commuting with its multiplication commutes with the action of `R[A]` through
the evaluation at `θ`. -/
private theorem smulCommClass_charAlgebra (θ : A →* O) (S : Type*) [SMul S O]
    [SMulCommClass S O O] :
    letI := charAlgebra R θ
    SMulCommClass R[A] S O :=
  letI := charAlgebra R θ
  ⟨fun x s c ↦ by rw [Algebra.smul_def, mul_smul_comm, ← Algebra.smul_def]⟩

/-- **The `θ`-coinvariants** `M_θ = O ⊗_{R[A]} M` of a representation `δ` of a commutative monoid
`A` on `M`, for a character `θ : A →* O` with values in an `R`-algebra: the scalar extension of `M`
along the evaluation `R[A] → O`, `a ↦ θ a`. -/
def CharCoinvariants (δ : Representation R A M) (θ : A →* O) : Type _ :=
  letI := charAlgebra R θ
  O ⊗[R[A]] δ.asModule

namespace CharCoinvariants

section Basic

variable (δ : Representation R A M) (θ : A →* O)

@[no_expose] instance : AddCommMonoid (CharCoinvariants δ θ) :=
  inferInstanceAs <| AddCommMonoid <|
    @TensorProduct R[A] _ O δ.asModule _ _ (charAlgebra R θ).toModule _

/-- Every action on the coefficients `O` commuting with its multiplication acts on the
`θ`-coinvariants. This covers `O` itself, `R`, and any ring over which `O` is an algebra. -/
@[no_expose] instance {S : Type*} [Semiring S] [Module S O] [SMulCommClass S O O] :
    Module S (CharCoinvariants δ θ) :=
  letI := charAlgebra R θ
  haveI := smulCommClass_charAlgebra (R := R) θ S
  TensorProduct.leftModule

instance {S S' : Type*} [Semiring S] [Semiring S'] [Module S O] [Module S' O]
    [SMulCommClass S O O] [SMulCommClass S' O O] [SMul S S'] [IsScalarTower S S' O] :
    IsScalarTower S S' (CharCoinvariants δ θ) :=
  letI := charAlgebra R θ
  haveI := smulCommClass_charAlgebra (R := R) θ S
  haveI := smulCommClass_charAlgebra (R := R) θ S'
  TensorProduct.isScalarTower_left

/-- The group structure is built from the action of `ℤ` through the coefficients, so that the
`ℤ`-module structure it induces is that action. -/
instance {O : Type*} [CommRing O] [Algebra R O] (θ : A →* O) :
    AddCommGroup (CharCoinvariants δ θ) :=
  Module.addCommMonoidToAddCommGroup ℤ

/-- In `O ⊗_{R[A]} M` the element `r • a` of `R[A]` moves across the tensor sign as the scalar
`r • θ a`. This is where the definition of `CharCoinvariants` is unfolded. -/
private theorem one_tmul_single_smul (a : A) (r : R) (x : δ.asModule) :
    letI := charAlgebra R θ
    (1 : O) ⊗ₜ[R[A]] (MonoidAlgebra.single a r • x) = (r • θ a) • ((1 : O) ⊗ₜ[R[A]] x) := by
  let := charAlgebra R θ
  rw [← smul_tmul, smul_tmul', Algebra.smul_def, RingHom.algebraMap_toAlgebra]
  simp

/-- The canonical map `M → M_θ`, `m ↦ 1 ⊗ m`. -/
def mk : M →ₗ[R] CharCoinvariants δ θ :=
  letI := charAlgebra R θ
  { toFun m := (1 : O) ⊗ₜ[R[A]] δ.asModuleEquiv.symm m
    map_add' _ _ := (congrArg _ (map_add _ _ _)).trans (tmul_add _ _ _)
    map_smul' r m := by
      have h := one_tmul_single_smul δ θ 1 r (δ.asModuleEquiv.symm m)
      rw [map_one, ← Algebra.algebraMap_eq_smul_one] at h
      rw [asModuleEquiv_symm_map_smul]
      -- The scalar tower is found on `CharCoinvariants δ θ`, which is the tensor product.
      exact h.trans (algebraMap_smul O r (_ : CharCoinvariants δ θ)) }

/-- The canonical map as a pure tensor. This is the only place where `mk` is unfolded. -/
private theorem mk_eq_tmul (m : M) :
    letI := charAlgebra R θ
    mk δ θ m = (1 : O) ⊗ₜ[R[A]] δ.asModuleEquiv.symm m :=
  rfl

/-- Each `a : A` acts on the `θ`-coinvariants as the scalar `θ a`. -/
@[simp]
theorem mk_self_apply (a : A) (m : M) : mk δ θ (δ a m) = θ a • mk δ θ m := by
  have h := one_tmul_single_smul δ θ a 1 (δ.asModuleEquiv.symm m)
  rwa [one_smul, ← MonoidAlgebra.of_apply, ← asModuleEquiv_symm_map_rho, ← mk_eq_tmul,
    ← mk_eq_tmul] at h

/-- The image of `M` spans the `θ`-coinvariants over `O`. -/
theorem span_range_mk : Submodule.span O (Set.range (mk δ θ)) = ⊤ := by
  let := charAlgebra R θ
  refine Submodule.eq_top_iff'.2 fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => exact add_mem hx hy
  | tmul c x =>
    rw [← mul_one c, ← smul_eq_mul, ← smul_tmul']
    refine Submodule.smul_mem _ c (Submodule.subset_span ⟨δ.asModuleEquiv x, ?_⟩)
    rw [mk_eq_tmul, LinearEquiv.symm_apply_apply]

variable {δ θ}

/-- Two `O`-linear maps out of the `θ`-coinvariants that agree on the image of `M` are equal. -/
@[ext]
theorem hom_ext [Module O N] [IsScalarTower R O N] {f g : CharCoinvariants δ θ →ₗ[O] N}
    (h : f.restrictScalars R ∘ₗ mk δ θ = g.restrictScalars R ∘ₗ mk δ θ) : f = g :=
  LinearMap.ext_on_range (span_range_mk δ θ) fun m ↦ LinearMap.congr_fun h m

variable (δ θ) in
/-- **The universal property of the `θ`-coinvariants**: an `R`-linear map `f` from `M` to an
`O`-module on which each `a : A` acts through `f` as the scalar `θ a` extends to an `O`-linear
map on `M_θ`. -/
def lift [Module O N] [IsScalarTower R O N] (f : M →ₗ[R] N)
    (hf : ∀ a m, f (δ a m) = θ a • f m) : CharCoinvariants δ θ →ₗ[O] N :=
  letI := charAlgebra R θ
  letI : Module R[A] N := Module.compHom N (algebraMap R[A] O)
  haveI : IsScalarTower R[A] O N := .of_algebraMap_smul fun _ _ ↦ rfl
  LinearMap.liftBaseChange O
    { toFun x := f (δ.asModuleEquiv x)
      map_add' _ _ := by simp
      map_smul' r x := by
        rw [asModuleEquiv_map_smul, RingHom.id_apply, ← algebraMap_smul O r (f _),
          RingHom.algebraMap_toAlgebra]
        induction r using MonoidAlgebra.induction_linear with
        | zero => simp
        | add r s hr hs => simp_all [add_smul]
        | single a c => simp [hf] }

@[simp]
theorem lift_mk [Module O N] [IsScalarTower R O N] (f : M →ₗ[R] N)
    (hf : ∀ a m, f (δ a m) = θ a • f m) (m : M) : lift δ θ f hf (mk δ θ m) = f m := by
  let := charAlgebra R θ
  let : Module R[A] N := Module.compHom N (algebraMap R[A] O)
  have : IsScalarTower R[A] O N := .of_algebraMap_smul fun _ _ ↦ rfl
  rw [mk_eq_tmul]
  -- `lift` is `LinearMap.liftBaseChange` by definition.
  exact (LinearMap.liftBaseChange_one_tmul ..).trans
    (congrArg f (δ.asModuleEquiv.apply_symm_apply m))

end Basic

section Map

variable {δ : Representation R A M} {δ' : Representation R A N} {δ'' : Representation R A P}
  (θ : A →* O)

/-- The `O`-linear map `M_θ → N_θ` induced by an intertwining map `M → N`. -/
def map (f : IntertwiningMap δ δ') : CharCoinvariants δ θ →ₗ[O] CharCoinvariants δ' θ :=
  lift δ θ (mk δ' θ ∘ₗ f.toLinearMap) fun a m ↦ by simp [f.isIntertwining]

@[simp]
theorem map_mk (f : IntertwiningMap δ δ') (m : M) : map θ f (mk δ θ m) = mk δ' θ (f m) :=
  lift_mk ..

@[simp]
theorem map_id : map θ (IntertwiningMap.id δ) = LinearMap.id := by
  ext m
  simp

theorem map_comp (g : IntertwiningMap δ' δ'') (f : IntertwiningMap δ δ') :
    map θ (g.comp f) = map θ g ∘ₗ map θ f := by
  ext m
  simp

/-- Equivalent representations have equivalent `θ`-coinvariants. -/
def congr (e : δ.Equiv δ') : CharCoinvariants δ θ ≃ₗ[O] CharCoinvariants δ' θ :=
  .ofLinearMap (map θ e.toIntertwiningMap) (map θ e.symm.toIntertwiningMap)
    (by ext m; simp) (by ext m; simp)

@[simp]
theorem congr_mk (e : δ.Equiv δ') (m : M) : congr θ e (mk δ θ m) = mk δ' θ (e m) := by
  simp [congr]

@[simp]
theorem congr_symm (e : δ.Equiv δ') : (congr θ e).symm = congr θ e.symm := by
  ext x
  simp [congr]

end Map

section Free

variable {δ : Representation R A M} (θ : A →* O) {ι : Type*}

/-- **A basis over the group algebra gives a basis of every module of coinvariants**: the images
in `M_θ` of an `R[A]`-basis of `M` form an `O`-basis, for every character `θ`. No condition on the
order of `A` is needed. -/
def basis (b : Module.Basis ι R[A] δ.asModule) : Module.Basis ι O (CharCoinvariants δ θ) :=
  letI := charAlgebra R θ
  b.baseChange O

@[simp]
theorem basis_apply (b : Module.Basis ι R[A] δ.asModule) (i : ι) :
    basis θ b i = mk δ θ (δ.asModuleEquiv (b i)) := by
  let := charAlgebra R θ
  rw [mk_eq_tmul, LinearEquiv.symm_apply_apply]
  -- `basis` is `Module.Basis.baseChange` by definition.
  exact b.baseChange_apply O i

instance [Module.Free R[A] δ.asModule] : Module.Free O (CharCoinvariants δ θ) :=
  .of_basis (basis θ (Module.Free.chooseBasis R[A] δ.asModule))

instance [Module.Finite R[A] δ.asModule] : Module.Finite O (CharCoinvariants δ θ) :=
  letI := charAlgebra R θ
  Module.Finite.base_change R[A] O δ.asModule

/-- **Every character has coinvariants of the same rank**: if `O` is nontrivial and `M` is free
over `R[A]`, the rank of `M_θ` over `O` is the rank of `M` over `R[A]`. -/
theorem finrank_eq [Nontrivial O] [Module.Free R[A] δ.asModule] :
    Module.finrank O (CharCoinvariants δ θ) = Module.finrank R[A] δ.asModule :=
  letI := charAlgebra R θ
  have : Nontrivial R[A] := (algebraMap R[A] O).domain_nontrivial
  Module.finrank_baseChange

end Free

section BaseChange

variable (δ : Representation R A M) (θ : A →* O) {k : Type*} [CommSemiring k] [Algebra R k]
  [Algebra O k] [IsScalarTower R O k] (θ' : A →* k) (h : ∀ a, algebraMap O k (θ a) = θ' a)

/-- **Coinvariants commute with extension of the coefficients**: if `θ' : A →* k` is the composite
of `θ : A →* O` with `O → k`, then `k ⊗[O] M_θ` is `M_θ'`, by `c ⊗ mk m ↦ c • mk m`. -/
def baseChangeEquiv : k ⊗[O] CharCoinvariants δ θ ≃ₗ[k] CharCoinvariants δ θ' :=
  .ofLinearMap
    ((lift δ θ (mk δ θ') fun a m ↦ by
      rw [mk_self_apply, ← h, algebraMap_smul]).liftBaseChange k)
    (lift δ θ' ((TensorProduct.mk O k _ 1).restrictScalars R ∘ₗ mk δ θ) fun a m ↦ by
      simp [← h])
    (by ext m; simp)
    (by ext m; simp)

@[simp]
theorem baseChangeEquiv_tmul_mk (c : k) (m : M) :
    baseChangeEquiv δ θ θ' h (c ⊗ₜ mk δ θ m) = c • mk δ θ' m := by
  simp [baseChangeEquiv]

@[simp]
theorem baseChangeEquiv_symm_mk (m : M) :
    (baseChangeEquiv δ θ θ' h).symm (mk δ θ' m) = 1 ⊗ₜ mk δ θ m := by
  simp [LinearEquiv.symm_apply_eq]

end BaseChange

end CharCoinvariants

open CharCoinvariants

section Action

variable {G : Type*} [Monoid G] (ρ : Representation R G M) (δ : Representation R A M)
  (hρδ : ∀ g a, Commute (ρ g) (δ a)) (θ : A →* O)

/-- **The action on the `θ`-coinvariants** of a representation `ρ` of `G` on `M` that commutes with
the action `δ` of `A`. -/
def charCoinvariantsRep : Representation O G (CharCoinvariants δ θ) where
  toFun g := CharCoinvariants.map θ ⟨ρ g, fun a ↦ (hρδ g a).eq⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

@[simp]
theorem charCoinvariantsRep_mk (g : G) (m : M) :
    charCoinvariantsRep ρ δ hρδ θ g (mk δ θ m) = mk δ θ (ρ g m) := by
  simp [charCoinvariantsRep]

/-- The `θ`-coinvariants, with the action of `G`, are the universal `O`-linear representation of
`G` with an equivariant map from `M` through which each `δ a` acts as the scalar `θ a`. -/
theorem isEigenQuotient_charCoinvariantsRep :
    TauCeti.IsEigenQuotient (fun _ : Unit ↦ ρ) (fun _ a ↦ δ a) θ (charCoinvariantsRep ρ δ hρδ θ)
      fun _ ↦ mk δ θ where
  map_apply _ g m := (charCoinvariantsRep_mk ρ δ hρδ θ g m).symm
  map_eigen _ a m := mk_self_apply δ θ a m
  span_eq_top := by rw [Set.iUnion_const, span_range_mk]
  existsUnique_comp W _ _ _ _ σ F hF :=
    ⟨lift δ θ (F ()) (hF.map_eigen ()), fun _ ↦ by ext; simp, fun φ hφ ↦ by
      ext m
      simpa using LinearMap.congr_fun (hφ ()) m⟩

section Residual

variable {k : Type*} [CommSemiring k] [Algebra O k]

section BaseChange

variable [Algebra R k] [IsScalarTower R O k]

/-- The comparison `Representation.CharCoinvariants.baseChangeEquiv` of `k ⊗[O] M_θ` with `M_θ'`,
where `θ'` is the composite of `θ` with `O → k`, is an equivalence of representations of `G`. -/
def charCoinvariantsBaseChangeEquiv (θ' : A →* k) (h : ∀ a, algebraMap O k (θ a) = θ' a) :
    ((charCoinvariantsRep ρ δ hρδ θ).baseChange k).Equiv (charCoinvariantsRep ρ δ hρδ θ') :=
  .mk (baseChangeEquiv δ θ θ' h) fun g ↦ by ext; simp

@[simp]
theorem charCoinvariantsBaseChangeEquiv_tmul_mk (θ' : A →* k)
    (h : ∀ a, algebraMap O k (θ a) = θ' a) (c : k) (m : M) :
    charCoinvariantsBaseChangeEquiv ρ δ hρδ θ θ' h (c ⊗ₜ mk δ θ m) = c • mk δ θ' m := by
  rw [charCoinvariantsBaseChangeEquiv, Equiv.mk_apply, baseChangeEquiv_tmul_mk]

@[simp]
theorem charCoinvariantsBaseChangeEquiv_symm_mk (θ' : A →* k)
    (h : ∀ a, algebraMap O k (θ a) = θ' a) (m : M) :
    (charCoinvariantsBaseChangeEquiv ρ δ hρδ θ θ' h).symm (mk δ θ' m) = 1 ⊗ₜ mk δ θ m := by
  rw [charCoinvariantsBaseChangeEquiv, Equiv.mk_symm, Equiv.mk_apply, baseChangeEquiv_symm_mk]

end BaseChange

variable {θ} {θ₂ : A →* O}

/-- **Characters with equal reductions have coinvariants with isomorphic reductions**: if `θ` and
`θ₂` have the same composite with `O → k`, for instance to the residue field of a local ring `O`,
then `k ⊗[O] M_θ` and `k ⊗[O] M_θ₂` are equivalent representations of `G`, by
`c ⊗ mk m ↦ c ⊗ mk m`. The order of `A` need not be invertible in `O` or in `k`. -/
def charCoinvariantsResidualEquiv (h : ∀ a, algebraMap O k (θ a) = algebraMap O k (θ₂ a)) :
    ((charCoinvariantsRep ρ δ hρδ θ).baseChange k).Equiv
      ((charCoinvariantsRep ρ δ hρδ θ₂).baseChange k) :=
  letI : Algebra R k := Algebra.compHom k (algebraMap R O)
  haveI : IsScalarTower R O k := .of_algebraMap_eq fun _ ↦ rfl
  (charCoinvariantsBaseChangeEquiv ρ δ hρδ θ
    ((algebraMap O k : O →* k).comp θ₂) h).trans
    (charCoinvariantsBaseChangeEquiv ρ δ hρδ θ₂ _ fun _ ↦ rfl).symm

@[simp]
theorem charCoinvariantsResidualEquiv_tmul_mk
    (h : ∀ a, algebraMap O k (θ a) = algebraMap O k (θ₂ a)) (c : k) (m : M) :
    charCoinvariantsResidualEquiv ρ δ hρδ h (c ⊗ₜ mk δ θ m) = c ⊗ₜ mk δ θ₂ m := by
  let : Algebra R k := Algebra.compHom k (algebraMap R O)
  have : IsScalarTower R O k := .of_algebraMap_eq fun _ ↦ rfl
  simp [charCoinvariantsResidualEquiv, smul_tmul']

@[simp]
theorem charCoinvariantsResidualEquiv_symm_tmul_mk
    (h : ∀ a, algebraMap O k (θ a) = algebraMap O k (θ₂ a)) (c : k) (m : M) :
    (charCoinvariantsResidualEquiv ρ δ hρδ h).symm (c ⊗ₜ mk δ θ₂ m) = c ⊗ₜ mk δ θ m := by
  rw [← charCoinvariantsResidualEquiv_tmul_mk ρ δ hρδ h, Equiv.symm_apply_apply]

end Residual

section PrimePower

variable {k : Type*} [CommRing k] [IsReduced k] [Algebra O k]

/-- **A factor of `p`-power order disappears modulo `p`**: if `ψ` has order dividing `p ^ n` and
`k` is a reduced `O`-algebra of exponential characteristic `p`, then `k ⊗[O] M_(θψ)` and
`k ⊗[O] M_θ` are equivalent representations of `G`. -/
def charCoinvariantsResidualEquivOfPowEqOne (p n : ℕ) [ExpChar k p] {ψ : A →* O}
    (hψ : ψ ^ p ^ n = 1) :
    ((charCoinvariantsRep ρ δ hρδ (θ * ψ)).baseChange k).Equiv
      ((charCoinvariantsRep ρ δ hρδ θ).baseChange k) :=
  charCoinvariantsResidualEquiv ρ δ hρδ fun a ↦ by
    rw [mul_apply, map_mul, ψ.map_apply_eq_one_of_pow_expChar_pow_eq_one hψ, mul_one]

@[simp]
theorem charCoinvariantsResidualEquivOfPowEqOne_tmul_mk (p n : ℕ) [ExpChar k p] {ψ : A →* O}
    (hψ : ψ ^ p ^ n = 1) (c : k) (m : M) :
    charCoinvariantsResidualEquivOfPowEqOne ρ δ hρδ θ p n hψ (c ⊗ₜ mk δ (θ * ψ) m) =
      c ⊗ₜ mk δ θ m := by
  rw [charCoinvariantsResidualEquivOfPowEqOne, charCoinvariantsResidualEquiv_tmul_mk]

@[simp]
theorem charCoinvariantsResidualEquivOfPowEqOne_symm_tmul_mk (p n : ℕ) [ExpChar k p] {ψ : A →* O}
    (hψ : ψ ^ p ^ n = 1) (c : k) (m : M) :
    (charCoinvariantsResidualEquivOfPowEqOne ρ δ hρδ θ p n hψ).symm (c ⊗ₜ mk δ θ m) =
      c ⊗ₜ mk δ (θ * ψ) m := by
  rw [charCoinvariantsResidualEquivOfPowEqOne, charCoinvariantsResidualEquiv_symm_tmul_mk]

end PrimePower

end Action

section Eigenspace

/-- A representation commuting with `δ` preserves the eigensubmodules of the scalar extension
of `δ`. -/
theorem charEigenspace_baseChange_le_comap {R A M O G : Type*} [CommSemiring R] [Monoid A]
    [AddCommGroup M] [Module R M] [CommRing O] [Algebra R O] [Monoid G] (δ : Representation R A M)
    (χ : A →* Oˣ) (ρ : Representation R G M) (hρδ : ∀ g a, Commute (ρ g) (δ a)) (g : G) :
    (δ.baseChange O).charEigenspace χ ≤
      ((δ.baseChange O).charEigenspace χ).comap (ρ.baseChange O g) := fun v hv ↦ by
  -- `ρ g` is an intertwining map from `δ` to itself.
  let f : IntertwiningMap δ δ := ⟨ρ g, fun a ↦ (hρδ g a).eq⟩
  have hf : f.baseChange O v = ρ.baseChange O g v := by
    rw [IntertwiningMap.coe_baseChange, baseChange_apply]
  rw [Submodule.mem_comap, ← hf]
  exact (f.baseChange O).apply_mem_charEigenspace χ hv

variable {R A M O : Type*} [CommSemiring R] [CommGroup A] [AddCommGroup M] [Module R M] [CommRing O]
  [Algebra R O] (δ : Representation R A M) (χ : A →* Oˣ)

/-- The projection `O ⊗[R] M → M_χ` carries the action of `a` to the scalar `χ a`. -/
private theorem liftBaseChange_mk_baseChange_apply (a : A) (v : O ⊗[R] M) :
    (mk δ ((Units.coeHom O).comp χ)).liftBaseChange O (δ.baseChange O a v) =
      (χ a : O) • (mk δ ((Units.coeHom O).comp χ)).liftBaseChange O v := by
  induction v using TensorProduct.inductionOn with
  | add v w hv hw => rw [map_add, map_add, hv, hw, map_add, smul_add]
  | tmul c m => simp [smul_comm c]

/-- The projection `O ⊗[R] M → M_χ` carries the character sum of `v` to `#A` times the image
of `v`. -/
private theorem liftBaseChange_mk_charSum [Fintype A] (v : O ⊗[R] M) :
    (mk δ ((Units.coeHom O).comp χ)).liftBaseChange O ((δ.baseChange O).charSum χ v) =
      Nat.card A • (mk δ ((Units.coeHom O).comp χ)).liftBaseChange O v := by
  simp only [charSum_apply, map_sum, map_smul, liftBaseChange_mk_baseChange_apply, smul_smul,
    Units.inv_mul, one_smul, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]

/-- The character sum of `O ⊗[R] M` factors through the projection onto `M_χ`. -/
private theorem exists_comp_liftBaseChange_mk_eq_charSum [Fintype A] :
    ∃ s : CharCoinvariants δ ((Units.coeHom O).comp χ) →ₗ[O] O ⊗[R] M,
      s ∘ₗ (mk δ ((Units.coeHom O).comp χ)).liftBaseChange O = (δ.baseChange O).charSum χ := by
  refine ⟨lift δ _ (((δ.baseChange O).charSum χ).restrictScalars R ∘ₗ
    TensorProduct.mk R O M 1) fun a m ↦ ?_, by ext m; simp⟩
  simpa using (δ.baseChange O).charSum_self_apply χ a (1 ⊗ₜ m)

private theorem bijective_liftBaseChange_mk_comp_subtype (hA : IsUnit (Nat.card A : O)) :
    Function.Bijective ((mk δ ((Units.coeHom O).comp χ)).liftBaseChange O ∘ₗ
      ((δ.baseChange O).charEigenspace χ).subtype) := by
  cases finite_or_infinite A with
  | inr _ =>
    -- The order of `A` is `0`, so `O` is the zero ring and both modules are trivial.
    rw [Nat.card_eq_zero_of_infinite, Nat.cast_zero, isUnit_zero_iff] at hA
    have := subsingleton_of_zero_eq_one hA
    have := Module.subsingleton O (CharCoinvariants δ ((Units.coeHom O).comp χ))
    have := Module.subsingleton O ((δ.baseChange O).charEigenspace χ)
    exact ⟨Function.injective_of_subsingleton _, Function.surjective_to_subsingleton _⟩
  | inl _ =>
  have := Fintype.ofFinite A
  constructor
  · refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨v, hv⟩ h0
    obtain ⟨s, hs⟩ := exists_comp_liftBaseChange_mk_eq_charSum δ χ
    have h : Nat.card A • v = 0 := by
      rw [← charSum_apply_of_mem _ χ hv, ← hs, LinearMap.comp_apply]
      exact (congrArg s h0).trans (map_zero s)
    rw [← Nat.cast_smul_eq_nsmul O, hA.smul_eq_zero] at h
    exact Subtype.ext h
  · have hsurj : Function.Surjective ((mk δ ((Units.coeHom O).comp χ)).liftBaseChange O) := by
      rw [← LinearMap.range_eq_top, LinearMap.range_liftBaseChange, LinearMap.coe_range,
        span_range_mk]
    intro x
    obtain ⟨v, rfl⟩ := hsurj x
    refine ⟨((hA.unit⁻¹ : Oˣ) : O) • ⟨_, (δ.baseChange O).charSum_apply_mem χ v⟩, ?_⟩
    rw [map_smul, LinearMap.comp_apply, Submodule.subtype_apply, liftBaseChange_mk_charSum,
      ← Nat.cast_smul_eq_nsmul O, smul_smul, IsUnit.val_inv_mul, one_smul]

/-- **When the order of `A` is a unit, coinvariants are eigenvectors**: the projection
`O ⊗[R] M → M_χ`, `c ⊗ m ↦ c • mk m`, restricts to an isomorphism from the `χ`-eigensubmodule of
`O ⊗[R] M` onto the `χ`-coinvariants. -/
def charEigenspaceEquivCharCoinvariants (hA : IsUnit (Nat.card A : O)) :
    (δ.baseChange O).charEigenspace χ ≃ₗ[O]
      CharCoinvariants δ ((Units.coeHom O).comp χ) :=
  .ofBijective _ (bijective_liftBaseChange_mk_comp_subtype δ χ hA)

@[simp]
theorem charEigenspaceEquivCharCoinvariants_apply (hA : IsUnit (Nat.card A : O))
    (v : (δ.baseChange O).charEigenspace χ) :
    charEigenspaceEquivCharCoinvariants δ χ hA v =
      (mk δ ((Units.coeHom O).comp χ)).liftBaseChange O (v : O ⊗[R] M) :=
  LinearEquiv.ofBijective_apply ..

/-- The order of `A` times the inverse of `Representation.charEigenspaceEquivCharCoinvariants` is
the character sum. -/
theorem natCard_smul_charEigenspaceEquivCharCoinvariants_symm_mk [Fintype A]
    (hA : IsUnit (Nat.card A : O)) (m : M) :
    Nat.card A • (((charEigenspaceEquivCharCoinvariants δ χ hA).symm (mk δ _ m) :
      (δ.baseChange O).charEigenspace χ) : O ⊗[R] M) = (δ.baseChange O).charSum χ (1 ⊗ₜ m) := by
  have h : Nat.card A • (charEigenspaceEquivCharCoinvariants δ χ hA).symm (mk δ _ m) =
      ⟨_, (δ.baseChange O).charSum_apply_mem χ (1 ⊗ₜ m)⟩ := by
    rw [← map_nsmul, LinearEquiv.symm_apply_eq, charEigenspaceEquivCharCoinvariants_apply,
      liftBaseChange_mk_charSum, LinearMap.liftBaseChange_one_tmul]
  simpa using congrArg Subtype.val h

variable {G : Type*} [Monoid G] (ρ : Representation R G M) (hρδ : ∀ g a, Commute (ρ g) (δ a))

/-- **When the order of `A` is a unit, the action on the `χ`-coinvariants is the action on the
`χ`-eigensubmodule** of `O ⊗[R] M`, through the projection `c ⊗ m ↦ c • mk m`. -/
def charEigenspaceRepEquivCharCoinvariantsRep (hA : IsUnit (Nat.card A : O)) :
    ((ρ.baseChange O).subrepresentation _ (charEigenspace_baseChange_le_comap δ χ ρ hρδ)).Equiv
      (charCoinvariantsRep ρ δ hρδ ((Units.coeHom O).comp χ)) :=
  .mk (charEigenspaceEquivCharCoinvariants δ χ hA) fun g ↦ LinearMap.ext fun v ↦ by
    simpa using ((LinearMap.isIntertwiningMap_liftBaseChange_iff ρ _ _).2 fun g m ↦
      (charCoinvariantsRep_mk ρ δ hρδ _ g m).symm).isIntertwining g (v : O ⊗[R] M)

@[simp]
theorem charEigenspaceRepEquivCharCoinvariantsRep_apply (hA : IsUnit (Nat.card A : O))
    (v : (δ.baseChange O).charEigenspace χ) :
    charEigenspaceRepEquivCharCoinvariantsRep δ χ ρ hρδ hA v =
      (mk δ ((Units.coeHom O).comp χ)).liftBaseChange O (v : O ⊗[R] M) := by
  rw [charEigenspaceRepEquivCharCoinvariantsRep, Equiv.mk_apply,
    charEigenspaceEquivCharCoinvariants_apply]

section Rational

variable {S : Type*} [CommRing S] [Algebra R S] [Algebra S O] [IsScalarTower R S O]
  (θ : A →* S) (h : ∀ a, algebraMap S O (θ a) = χ a)

/-- **The coinvariants realize the eigensubmodule after extension of scalars.** If `χ : A →* Oˣ`
is the image of a character `θ : A →* S` under `S → O`, and the order of `A` is a unit in `O`, then
`O ⊗[S] M_θ` is the `χ`-eigensubmodule of `O ⊗[R] M`, compatibly with the action of `G`. For `S`
the valuation ring of a finite extension `O` of `ℚ_ℓ`, this says that `M_θ` realizes the
`χ`-eigenspace once `ℓ` is inverted, also when `ℓ` divides the order of `A`. -/
def baseChangeCharCoinvariantsRepEquivCharEigenspaceRep (hA : IsUnit (Nat.card A : O)) :
    ((charCoinvariantsRep ρ δ hρδ θ).baseChange O).Equiv
      ((ρ.baseChange O).subrepresentation _ (charEigenspace_baseChange_le_comap δ χ ρ hρδ)) :=
  (charCoinvariantsBaseChangeEquiv ρ δ hρδ θ ((Units.coeHom O).comp χ) fun a ↦ by
    rw [h, MonoidHom.comp_apply, Units.coeHom_apply]).trans
    (charEigenspaceRepEquivCharCoinvariantsRep δ χ ρ hρδ hA).symm

/-- The order of `A` times the image of `c ⊗ mk m` under
`Representation.baseChangeCharCoinvariantsRepEquivCharEigenspaceRep` is `c` times the character
sum of `1 ⊗ m`. -/
theorem natCard_smul_baseChangeCharCoinvariantsRepEquivCharEigenspaceRep_tmul_mk [Fintype A]
    (hA : IsUnit (Nat.card A : O)) (c : O) (m : M) :
    Nat.card A • ((baseChangeCharCoinvariantsRepEquivCharEigenspaceRep δ χ ρ hρδ θ h hA
      (c ⊗ₜ mk δ θ m) : (δ.baseChange O).charEigenspace χ) : O ⊗[R] M) =
      c • (δ.baseChange O).charSum χ (1 ⊗ₜ m) := by
  rw [baseChangeCharCoinvariantsRepEquivCharEigenspaceRep, Equiv.trans_apply,
    charCoinvariantsBaseChangeEquiv_tmul_mk, map_smul, Submodule.coe_smul, smul_comm,
    charEigenspaceRepEquivCharCoinvariantsRep, Equiv.mk_symm, Equiv.mk_apply,
    natCard_smul_charEigenspaceEquivCharCoinvariants_symm_mk]

/-- The inverse of `Representation.baseChangeCharCoinvariantsRepEquivCharEigenspaceRep` is the
restriction to the `χ`-eigensubmodule of the `O`-linear map `O ⊗[R] M → O ⊗[S] M_θ`,
`c ⊗ m ↦ c ⊗ mk m`. -/
@[simp]
theorem baseChangeCharCoinvariantsRepEquivCharEigenspaceRep_symm_apply
    (hA : IsUnit (Nat.card A : O)) (v : (δ.baseChange O).charEigenspace χ) :
    (baseChangeCharCoinvariantsRepEquivCharEigenspaceRep δ χ ρ hρδ θ h hA).symm v =
      ((TensorProduct.mk S O _ 1).restrictScalars R ∘ₗ mk δ θ).liftBaseChange O
        (v : O ⊗[R] M) := by
  have hχ (a : A) : algebraMap S O (θ a) = (Units.coeHom O).comp χ a := by
    rw [h, MonoidHom.comp_apply, Units.coeHom_apply]
  have h₁ : (charCoinvariantsBaseChangeEquiv ρ δ hρδ θ ((Units.coeHom O).comp χ)
      hχ).toLinearEquiv.toLinearMap ∘ₗ
        ((TensorProduct.mk S O _ 1).restrictScalars R ∘ₗ mk δ θ).liftBaseChange O =
      (mk δ ((Units.coeHom O).comp χ)).liftBaseChange O := by
    ext m
    simp
  have h₂ := LinearMap.congr_fun h₁ v
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Equiv.toLinearEquiv_apply,
    Equiv.coe_toIntertwiningMap] at h₂
  have h₃ : baseChangeCharCoinvariantsRepEquivCharEigenspaceRep δ χ ρ hρδ θ h hA
      (((TensorProduct.mk S O _ 1).restrictScalars R ∘ₗ mk δ θ).liftBaseChange O
        (v : O ⊗[R] M)) = v := by
    rw [baseChangeCharCoinvariantsRepEquivCharEigenspaceRep, Equiv.trans_apply, h₂,
      ← charEigenspaceRepEquivCharCoinvariantsRep_apply δ χ ρ hρδ hA, Equiv.symm_apply_apply]
  simpa only [Equiv.symm_apply_apply] using
    (congrArg (baseChangeCharCoinvariantsRepEquivCharEigenspaceRep δ χ ρ hρδ θ h hA).symm h₃).symm

end Rational

end Eigenspace

end

end Representation
