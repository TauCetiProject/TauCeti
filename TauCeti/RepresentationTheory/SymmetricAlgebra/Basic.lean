/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Subrepresentation
public import Mathlib.RingTheory.Invariant.Basic
public import TauCeti.LinearAlgebra.SymmetricAlgebra.GradedMap
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Semilinear

/-!
# The induced action on a symmetric algebra and its invariant subalgebra

A representation `ρ` of a monoid `G` on a module `M` extends multiplicatively to the symmetric
algebra `Sym M`: each `ρ g` induces the algebra endomorphism `SymmetricAlgebra.map (ρ g)`. Taking
`M = V*` with the contragredient representation `Representation.dual` gives the action of `G` on
polynomial functions on `V`, the starting point of the invariant theory of finite linear groups.

The induced action preserves the grading of `Sym M` by homogeneous degree. Its fixed points form a
subalgebra, the *invariant subalgebra* `Sym(M)^G`, which is homogeneous: every homogeneous
component of an invariant is again invariant. Restricting the action to a homogeneous
component `Symⁿ M` gives a representation whose invariants are the degree-`n` part of
`Sym(M)^G`; these are the pieces whose dimensions form the Hilbert series of the invariant
subalgebra. In degree one the invariants are exactly the invariant vectors of `M`. For a finite
group `G`, `Sym M` is integral over its invariants: an element `p` is a root of the monic
polynomial `∏ g, (X - g • p)`, whose coefficients are invariant
(`Algebra.IsInvariant.isIntegral`).

Each `ρ g` fixes the invariant subalgebra pointwise, so it is linear over it; this gives the
representation `Representation.symmetricAlgebraOverInvariants` of `G` on `Sym M` as a module over
`Sym(M)^G`, whose invariants are `Sym(M)^G` itself.

Since the representation `ρ` is data that instance search cannot infer, the induced action is
bundled as `Representation.symmetricAlgebraMulSemiringAction` for local use, rather than
registered as an instance; this gives access to the `MulSemiringAction` API, in particular to
Mathlib's invariant extensions `Algebra.IsInvariant`.

## Main definitions

* `Representation.symmetricAlgebra`: the representation of `G` on `Sym M` induced by `ρ`.
* `Representation.symmetricAlgebraMulSemiringAction`: the same action, bundled as an action by
  semiring endomorphisms.
* `Representation.symmetricAlgebraAut`: for a group `G`, the same action as a monoid homomorphism
  from `G` to the algebra automorphisms of `Sym M`.
* `Representation.symmetricAlgebraInvariants`: the subalgebra of `Sym M` fixed by every `ρ g`.
* `Representation.symmetricAlgebraOverInvariants`: the induced action on `Sym M`, as a
  representation by linear maps over the invariant subalgebra.
* `Representation.symmetricAlgebraHomogeneous`: the representation of `G` on the degree-`n`
  homogeneous component `Symⁿ M`.
* `Representation.symmetricAlgebraProj`: the projection of `Sym M` onto its component of degree
  `n`, as an intertwining map.
* `Representation.invariantsSymmetricAlgebraHomogeneousOneEquiv`: the linear equivalence between
  the invariants of `Sym¹ M` and `M^G`.

## Main results

* `Representation.symmetricAlgebra_mem_homogeneousSubmodule` and
  `Representation.decompose_symmetricAlgebra`: the induced action preserves degrees and commutes
  with taking homogeneous components.
* `Representation.symmetricAlgebra_tprod_smul`: multiplication by an invariant element commutes
  with the action on `Sym M ⊗ W`.
* `Representation.isHomogeneous_symmetricAlgebraInvariants`: the invariant subalgebra is a
  homogeneous subalgebra.
* `Representation.toSubmodule_symmetricAlgebraInvariants`: as a submodule, it is the module of
  invariants of the induced representation.
* `Representation.ι_mem_symmetricAlgebraInvariants_iff`,
  `Representation.finrank_invariants_symmetricAlgebraHomogeneous_one`, and
  `Representation.finrank_symmetricAlgebraInvariants_inf_homogeneousSubmodule_one`: its degree-one
  part is `M^G` and has rank `finrank R ρ.invariants`.
* `Representation.ι_pow_mem_symmetricAlgebraInvariants`: a power of an eigenvector is invariant when
  the same power of its eigenvalues is `1`.
* `Representation.symmetricAlgebraInvariants_eq_bot_of_subsingleton`: on the zero module the
  invariants are the scalars.
* `Representation.map_symmetricAlgebraInvariants_of_leftInverse`: an intertwining map with an
  intertwining right inverse carries the invariant subalgebra onto the invariant subalgebra.
* `Representation.map_symmetricAlgebraInvariants_of_surjective`: so does a linear equivalence
  that is equivariant along a surjective homomorphism of the acting monoids.
* `Representation.map_symmetricAlgebraInvariants_of_equivOp`: the case of a subgroup acting on one
  module and, through its opposite, on the other, with the opposite of `w` matched to `w⁻¹`.
* `Representation.mem_invariants_symmetricAlgebraOverInvariants_iff`: the invariants of the
  action over the invariant subalgebra are the invariant subalgebra.
* `Representation.symmetricAlgebraHomogeneous_apply`: on `Symⁿ M`, `g` acts by the map
  `homogeneousSubmoduleMapₛₗ (ρ g) n` induced on degree `n`.
* `Representation.map_subtype_invariants_symmetricAlgebraHomogeneous` and
  `Representation.finrank_invariants_symmetricAlgebraHomogeneous`: the invariants of `Symⁿ M` are
  the degree-`n` part of the invariant subalgebra.
* `Representation.faithfulSMul_symmetricAlgebraMulSemiringAction_iff`: the bundled action is
  faithful exactly when `ρ` is.
* `Representation.symmetricAlgebraInvariants_eq_fixedPoints` and
  `Representation.isInvariant_symmetricAlgebraInvariants`: it is the fixed subalgebra of the
  bundled action, and `Sym M` is an invariant extension of it in the sense of
  `Algebra.IsInvariant`.
* `Representation.symmetricAlgebraInvariants_comp_subtype`: the invariants of the restriction to
  a subgroup `H` are the fixed points of `H` under the bundled action of `G`.
* `Representation.symmetricAlgebraInvariants_le_comp` and
  `Representation.symmetricAlgebraInvariants_dual_le_comp_subtype`: pulling a representation back
  along a monoid homomorphism or restricting to a subgroup enlarges the invariant subalgebra.
* `Representation.isIntegral_symmetricAlgebraInvariants`: for a finite group, `Sym M` is integral
  over the invariant subalgebra.

## References

* L. Smith, *Polynomial Invariants of Finite Groups*, A K Peters (1995), Chapters 1 and 2.
* R. P. Stanley, *Invariants of finite groups and their applications to combinatorics*,
  Bull. Amer. Math. Soc. (N.S.) **1** (1979), 475–511.
* The construction of `Representation.symmetricAlgebra` follows the template of
  `Representation.symmetricPower` in `TauCeti.RepresentationTheory.SymmetricPower`.
-/

public section

open TauCeti.SymmetricAlgebra

open scoped TensorProduct

namespace Representation

variable {R G M : Type*}

section CommSemiring

variable [CommSemiring R] [Monoid G] [AddCommMonoid M] [Module R M]
variable (ρ : Representation R G M)

/-- The representation of `G` on the symmetric algebra `Sym M` induced by a representation `ρ`
on `M`: the element `g` acts by the algebra endomorphism extending `ρ g` multiplicatively.

For the contragredient representation `ρ.dual`, this is the action on polynomial functions. -/
noncomputable def symmetricAlgebra : Representation R G (SymmetricAlgebra R M) where
  toFun g := (SymmetricAlgebra.map R (ρ g)).toLinearMap
  map_one' := by
    rw [ρ.map_one, Module.End.one_eq_id, SymmetricAlgebra.map_id, Module.End.one_eq_id,
      AlgHom.toLinearMap_id]
  map_mul' g h := by
    rw [ρ.map_mul, Module.End.mul_eq_comp, ← SymmetricAlgebra.map_comp_map, AlgHom.comp_toLinearMap,
      Module.End.mul_eq_comp]

/-- The induced action of `g` is the symmetric-algebra map induced by `ρ g`. -/
@[simp]
theorem symmetricAlgebra_apply (g : G) (p : SymmetricAlgebra R M) :
    ρ.symmetricAlgebra g p = SymmetricAlgebra.map R (ρ g) p :=
  (rfl)

/-- The action induced by a representation pulled back along `f : G' →* G` is the induced action
of `f g`. -/
theorem symmetricAlgebra_comp_apply {G' : Type*} [Monoid G'] (f : G' →* G) (g : G') :
    Representation.symmetricAlgebra (ρ.comp f) g = ρ.symmetricAlgebra (f g) :=
  LinearMap.ext fun p ↦ by simp

/-- The induced action applies `ρ` to a canonical generator.

This is intentionally not a simp lemma: `symmetricAlgebra_apply` followed by
`SymmetricAlgebra.map_apply_ι` already performs this simplification. -/
theorem symmetricAlgebra_ι (g : G) (m : M) :
    ρ.symmetricAlgebra g (SymmetricAlgebra.ι R M m) = SymmetricAlgebra.ι R M (ρ g m) := by
  rw [symmetricAlgebra_apply, SymmetricAlgebra.map_apply_ι]

/-- The induced action preserves every homogeneous degree. -/
theorem symmetricAlgebra_mem_homogeneousSubmodule (g : G) {n : ℕ} {p : SymmetricAlgebra R M}
    (hp : p ∈ homogeneousSubmodule R M n) :
    ρ.symmetricAlgebra g p ∈ homogeneousSubmodule R M n :=
  map_mem_homogeneousSubmodule (ρ g) hp

/-- The representation of `G` on the degree-`n` homogeneous component `Symⁿ M` of the symmetric
algebra: the restriction of `Representation.symmetricAlgebra` to this subrepresentation. -/
noncomputable def symmetricAlgebraHomogeneous (n : ℕ) :
    Representation R G (homogeneousSubmodule R M n) :=
  Subrepresentation.toRepresentation
    ⟨homogeneousSubmodule R M n, fun g _ ↦ ρ.symmetricAlgebra_mem_homogeneousSubmodule g⟩

/-- The action on `Symⁿ M` is computed in the symmetric algebra by the induced action. -/
@[simp]
theorem coe_symmetricAlgebraHomogeneous_apply (n : ℕ) (g : G)
    (p : homogeneousSubmodule R M n) :
    (ρ.symmetricAlgebraHomogeneous n g p : SymmetricAlgebra R M) = ρ.symmetricAlgebra g p :=
  (rfl)

/-- The action of `g` on `Symⁿ M` is the map `homogeneousSubmoduleMapₛₗ (ρ g) n` induced by
`ρ g` on degree `n`. -/
theorem symmetricAlgebraHomogeneous_apply (n : ℕ) (g : G) :
    ρ.symmetricAlgebraHomogeneous n g = homogeneousSubmoduleMapₛₗ (ρ g) n :=
  LinearMap.ext fun p ↦ Subtype.ext <| by
    rw [coe_symmetricAlgebraHomogeneous_apply, coe_homogeneousSubmoduleMapₛₗ_apply,
      SymmetricAlgebra.mapₛₗ_eq_map, symmetricAlgebra_apply, AlgHom.coe_toRingHom]

/-- The induced action commutes with taking homogeneous components. -/
theorem decompose_symmetricAlgebra (g : G) (p : SymmetricAlgebra R M) (n : ℕ) :
    (DirectSum.decompose (homogeneousSubmodule R M) (ρ.symmetricAlgebra g p) n :
        SymmetricAlgebra R M) =
      ρ.symmetricAlgebra g (DirectSum.decompose (homogeneousSubmodule R M) p n) := by
  simpa only [SymmetricAlgebra.gradedMap_apply, symmetricAlgebra_apply] using
    ((SymmetricAlgebra.gradedMap R (ρ g)).map_directSumDecompose (x := p) (i := n)).symm

/-- The projection of `Sym M` onto its component of degree `n`, as an intertwining map. -/
noncomputable def symmetricAlgebraProj (n : ℕ) :
    ρ.symmetricAlgebra.IntertwiningMap ρ.symmetricAlgebra where
  toLinearMap := GradedAlgebra.proj (homogeneousSubmodule R M) n
  isIntertwining' g := LinearMap.ext fun p ↦ by
    simp [GradedAlgebra.proj_apply, decompose_symmetricAlgebra, -symmetricAlgebra_apply]

/-- The linear map underlying `symmetricAlgebraProj` is the projection onto the component of degree
`n`. -/
@[simp]
theorem toLinearMap_symmetricAlgebraProj (n : ℕ) :
    (ρ.symmetricAlgebraProj n).toLinearMap = GradedAlgebra.proj (homogeneousSubmodule R M) n :=
  (rfl)

/-- `symmetricAlgebraProj` is the projection onto the component of degree `n` on elements. -/
@[simp]
theorem symmetricAlgebraProj_apply (n : ℕ) (p : SymmetricAlgebra R M) :
    ρ.symmetricAlgebraProj n p = GradedAlgebra.proj (homogeneousSubmodule R M) n p :=
  (rfl)

/-- The action of `G` on `Sym M` induced by `ρ`, bundled as an action by semiring
endomorphisms, for use with the API of `MulSemiringAction` (fixed points, orbit polynomials).
It is not an instance, since `ρ` cannot be inferred. -/
noncomputable abbrev symmetricAlgebraMulSemiringAction :
    MulSemiringAction G (SymmetricAlgebra R M) where
  smul g p := ρ.symmetricAlgebra g p
  one_smul := LinearMap.congr_fun (map_one ρ.symmetricAlgebra)
  mul_smul g h := LinearMap.congr_fun (map_mul ρ.symmetricAlgebra g h)
  smul_zero g := map_zero (ρ.symmetricAlgebra g)
  smul_add g := map_add (ρ.symmetricAlgebra g)
  smul_one g := (ρ.symmetricAlgebra_apply g 1).trans (map_one _)
  smul_mul g p q := (ρ.symmetricAlgebra_apply g (p * q)).trans <| (map_mul _ p q).trans <|
    congrArg₂ (· * ·) (ρ.symmetricAlgebra_apply g p).symm (ρ.symmetricAlgebra_apply g q).symm

/-- The bundled action is the induced representation. -/
theorem symmetricAlgebraMulSemiringAction_smul (g : G) (p : SymmetricAlgebra R M) :
    letI := ρ.symmetricAlgebraMulSemiringAction
    g • p = ρ.symmetricAlgebra g p :=
  (rfl)

/-- The bundled action commutes with scalar multiplication by `R`. -/
theorem smulCommClass_symmetricAlgebraMulSemiringAction :
    letI := ρ.symmetricAlgebraMulSemiringAction
    SMulCommClass G R (SymmetricAlgebra R M) :=
  letI := ρ.symmetricAlgebraMulSemiringAction
  ⟨fun g r p ↦ map_smul (ρ.symmetricAlgebra g) r p⟩

/-- The action of `G` on `Sym M` induced by `ρ` is faithful exactly when `ρ` is: an element of `G`
is determined by its action on the degree-one elements `ι m`. -/
theorem faithfulSMul_symmetricAlgebraMulSemiringAction_iff :
    letI := ρ.symmetricAlgebraMulSemiringAction
    FaithfulSMul G (SymmetricAlgebra R M) ↔ Function.Injective ρ := by
  let := ρ.symmetricAlgebraMulSemiringAction
  refine ⟨fun h g₁ g₂ hg ↦ h.eq_of_smul_eq_smul fun p ↦ ?_, fun hρ ↦
    ⟨fun h ↦ hρ <| LinearMap.ext fun m ↦ SymmetricAlgebra.ι_injective R M ?_⟩⟩
  · simp [symmetricAlgebraMulSemiringAction_smul, hg]
  · simpa [symmetricAlgebraMulSemiringAction_smul] using h (SymmetricAlgebra.ι R M m)

variable {ρ} in
/-- The symmetric-algebra map induced by an intertwining map intertwines the induced
representations. -/
theorem IsIntertwiningMap.symmetricAlgebraMap {N : Type*} [AddCommMonoid N] [Module R N]
    {ρ' : Representation R G N} {f : M →ₗ[R] N} (hf : IsIntertwiningMap ρ ρ' f) :
    IsIntertwiningMap ρ.symmetricAlgebra ρ'.symmetricAlgebra
      (SymmetricAlgebra.map R f).toLinearMap := by
  refine ⟨fun g p ↦ ?_⟩
  have h : (SymmetricAlgebra.map R f).comp (SymmetricAlgebra.map R (ρ g)) =
      (SymmetricAlgebra.map R (ρ' g)).comp (SymmetricAlgebra.map R f) := by
    simp only [SymmetricAlgebra.map_comp_map]
    exact congrArg _ (LinearMap.ext (hf.isIntertwining g))
  simpa only [symmetricAlgebra_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply] using
    DFunLike.congr_fun h p

/-- The invariant subalgebra `Sym(M)^G`: the elements of `Sym M` fixed by the induced action of
every element of `G`, that is, the fixed subalgebra `FixedPoints.subalgebra` of the bundled
action. -/
noncomputable def symmetricAlgebraInvariants : Subalgebra R (SymmetricAlgebra R M) :=
  letI := ρ.symmetricAlgebraMulSemiringAction
  haveI := ρ.smulCommClass_symmetricAlgebraMulSemiringAction
  FixedPoints.subalgebra R (SymmetricAlgebra R M) G

/-- An element of `Sym M` is invariant when every `g` fixes it. -/
@[simp]
theorem mem_symmetricAlgebraInvariants (p : SymmetricAlgebra R M) :
    p ∈ ρ.symmetricAlgebraInvariants ↔ ∀ g : G, ρ.symmetricAlgebra g p = p :=
  Iff.rfl

/-- The invariant subalgebra is the fixed subalgebra `FixedPoints.subalgebra` of the bundled
action `Representation.symmetricAlgebraMulSemiringAction`; this holds by definition. -/
theorem symmetricAlgebraInvariants_eq_fixedPoints :
    letI := ρ.symmetricAlgebraMulSemiringAction
    haveI := ρ.smulCommClass_symmetricAlgebraMulSemiringAction
    ρ.symmetricAlgebraInvariants = FixedPoints.subalgebra R (SymmetricAlgebra R M) G :=
  (rfl)

/-- Multiplication by an invariant element of `Sym M` commutes with the action of `G` on
`Sym M ⊗ W`. -/
theorem symmetricAlgebra_tprod_smul {W : Type*} [AddCommMonoid W] [Module R W]
    (τ : Representation R G W) (g : G) {q : SymmetricAlgebra R M}
    (hq : q ∈ ρ.symmetricAlgebraInvariants) (z : SymmetricAlgebra R M ⊗[R] W) :
    ρ.symmetricAlgebra.tprod τ g (q • z) = q • ρ.symmetricAlgebra.tprod τ g z := by
  induction z with
  | add z w hz hw => simp only [smul_add, map_add, hz, hw]
  | tmul p w =>
    have := (ρ.mem_symmetricAlgebraInvariants q).1 hq g
    simp_all [TensorProduct.smul_tmul']

/-- The invariant subalgebra is homogeneous: every homogeneous component of an invariant is
invariant. -/
theorem isHomogeneous_symmetricAlgebraInvariants :
    DirectSum.SetLike.IsHomogeneous (homogeneousSubmodule R M) ρ.symmetricAlgebraInvariants := by
  intro n p hp
  refine (ρ.mem_symmetricAlgebraInvariants _).2 fun g ↦ ?_
  rw [← decompose_symmetricAlgebra, (ρ.mem_symmetricAlgebraInvariants p).1 hp g]

/-- A degree-one element `ι m` is invariant exactly when `m` is a fixed vector of `ρ`. -/
theorem ι_mem_symmetricAlgebraInvariants_iff (m : M) :
    SymmetricAlgebra.ι R M m ∈ ρ.symmetricAlgebraInvariants ↔ ∀ g : G, ρ g m = m := by
  simp only [mem_symmetricAlgebraInvariants, symmetricAlgebra_ι,
    (SymmetricAlgebra.ι_injective R M).eq_iff]

variable {ρ} in
/-- If each `g` multiplies `v` by a scalar `c g` with `c g ^ n = 1`, the power `v ^ n` is an
invariant of the symmetric algebra. -/
theorem ι_pow_mem_symmetricAlgebraInvariants {v : M} {c : G → R} (h : ∀ g, ρ g v = c g • v) {n : ℕ}
    (hc : ∀ g, c g ^ n = 1) : SymmetricAlgebra.ι R M v ^ n ∈ ρ.symmetricAlgebraInvariants :=
  (ρ.mem_symmetricAlgebraInvariants _).2 fun g ↦ by
    rw [symmetricAlgebra_apply, map_pow, SymmetricAlgebra.map_apply_ι, h, map_smul, smul_pow, hc,
      one_smul]

/-- On the zero module every invariant is a scalar, for every action. -/
@[simp]
theorem symmetricAlgebraInvariants_eq_bot_of_subsingleton [Subsingleton M] :
    ρ.symmetricAlgebraInvariants = ⊥ :=
  eq_bot_iff.2 fun p _ ↦ Algebra.mem_bot.2 <|
    (SymmetricAlgebra.algebraMap_bijective_of_subsingleton R M).surjective p

section Map

variable {ρ} {N : Type*} [AddCommMonoid N] [Module R N] {ρ' : Representation R G N}

/-- The symmetric-algebra map induced by an intertwining map sends invariants to invariants. -/
theorem map_mem_symmetricAlgebraInvariants {f : M →ₗ[R] N} (hf : IsIntertwiningMap ρ ρ' f)
    {p : SymmetricAlgebra R M} (hp : p ∈ ρ.symmetricAlgebraInvariants) :
    SymmetricAlgebra.map R f p ∈ ρ'.symmetricAlgebraInvariants := by
  refine (ρ'.mem_symmetricAlgebraInvariants _).2 fun g ↦ ?_
  rw [← AlgHom.toLinearMap_apply, ← hf.symmetricAlgebraMap.isIntertwining,
    (ρ.mem_symmetricAlgebraInvariants p).1 hp g, AlgHom.toLinearMap_apply]

/-- **Invariants of an equivariant retract.** If `f : M → N` intertwines `ρ` with `ρ'` and has
an intertwining right inverse, the induced map carries the invariant subalgebra of `ρ` onto that
of `ρ'`. For instance, when `N` is an invariant direct summand of `M`, every invariant of `Sym N`
is the image of an invariant of `Sym M`. -/
theorem map_symmetricAlgebraInvariants_of_leftInverse {f : M →ₗ[R] N} {s : N →ₗ[R] M}
    (hf : IsIntertwiningMap ρ ρ' f) (hs : IsIntertwiningMap ρ' ρ s)
    (hfs : Function.LeftInverse f s) :
    ρ.symmetricAlgebraInvariants.map (SymmetricAlgebra.map R f) =
      ρ'.symmetricAlgebraInvariants :=
  le_antisymm (Subalgebra.map_le.2 fun _ ↦ map_mem_symmetricAlgebraInvariants hf)
    fun q hq ↦ ⟨SymmetricAlgebra.map R s q, map_mem_symmetricAlgebraInvariants hs hq,
      (SymmetricAlgebra.leftInverse_map_iff R).mpr hfs q⟩

end Map

/-- Pulling a representation back along a monoid homomorphism enlarges its invariant subalgebra in
the symmetric algebra. -/
theorem symmetricAlgebraInvariants_le_comp {H : Type*} [Monoid H] (f : H →* G) :
    ρ.symmetricAlgebraInvariants ≤ Representation.symmetricAlgebraInvariants (ρ.comp f) :=
  fun p hp ↦ (mem_symmetricAlgebraInvariants _ p).2 fun h ↦ by
    rw [symmetricAlgebra_comp_apply]; exact (ρ.mem_symmetricAlgebraInvariants p).1 hp (f h)

/-- Pulling a representation back along a surjective homomorphism does not change its invariant
subalgebra in the symmetric algebra. This equality preserves the ambient graded algebra. -/
theorem symmetricAlgebraInvariants_comp_of_surjective {H : Type*} [Monoid H]
    (f : H →* G) (hf : Function.Surjective f) :
    Representation.symmetricAlgebraInvariants (ρ.comp f) = ρ.symmetricAlgebraInvariants :=
  le_antisymm
    (fun p hp ↦ (ρ.mem_symmetricAlgebraInvariants p).2 fun g ↦ by
      obtain ⟨h, rfl⟩ := hf g; simpa [symmetricAlgebra_comp_apply] using
        (mem_symmetricAlgebraInvariants (ρ.comp f) p).1 hp h)
    (ρ.symmetricAlgebraInvariants_le_comp f)

variable {ρ} in
/-- **Invariants under an isomorphism equivariant along a surjection.** If a linear equivalence
`e : N ≃ M` carries the action of each `h` on `N` to the action of `f h` on `M`, for a surjective
homomorphism `f : H →* G`, the induced map `Sym N → Sym M` carries the invariant subalgebra of `N`
onto that of `M`. -/
theorem map_symmetricAlgebraInvariants_of_surjective {H N : Type*} [Monoid H] [AddCommMonoid N]
    [Module R N] {σ : Representation R H N} (f : H →* G) (hf : Function.Surjective f)
    (e : N ≃ₗ[R] M) (he : ∀ h y, e (σ h y) = ρ (f h) (e y)) :
    σ.symmetricAlgebraInvariants.map (SymmetricAlgebra.map R (e : N →ₗ[R] M)) =
      ρ.symmetricAlgebraInvariants := by
  rw [← ρ.symmetricAlgebraInvariants_comp_of_surjective f hf]
  refine map_symmetricAlgebraInvariants_of_leftInverse (s := e.symm.toLinearMap) ⟨he⟩
    ⟨fun h x ↦ e.injective ?_⟩ e.apply_symm_apply
  simp only [LinearEquiv.coe_toLinearMap, MonoidHom.comp_apply, he, LinearEquiv.apply_symm_apply]

/-- **Invariants under an isomorphism matching an opposite action with inverses.** Let `S` be a
subgroup of a group, acting on `M` and, through its opposite `S.op`, on `N`. If a linear
equivalence `e : N ≃ M` carries the action of the opposite of `w` on `N` to the action of `w⁻¹` on
`M`, the induced map `Sym N → Sym M` carries the invariant subalgebra of `N` onto that of `M`. -/
theorem map_symmetricAlgebraInvariants_of_equivOp {A N : Type*} [Group A] {S : Subgroup A}
    [AddCommMonoid N] [Module R N] {σ : Representation R S.op N} {τ : Representation R S M}
    (e : N ≃ₗ[R] M) (he : ∀ w y, e (σ (S.equivOp w) y) = τ w⁻¹ (e y)) :
    σ.symmetricAlgebraInvariants.map (SymmetricAlgebra.map R (e : N →ₗ[R] M)) =
      τ.symmetricAlgebraInvariants := by
  -- `S.op ≃* S` sending the opposite of `w` to `w⁻¹`
  let f := ((MulEquiv.inv' S).trans (Subgroup.mopMulEquivOp S)).symm
  have hf (w : S) : f (S.equivOp w) = w⁻¹ := by simp [f]
  refine map_symmetricAlgebraInvariants_of_surjective f.toMonoidHom f.surjective e fun g y ↦ ?_
  obtain ⟨w, rfl⟩ := S.equivOp.surjective g
  rw [MulEquiv.coe_toMonoidHom, hf, he]

/-- The action of `G` on `Sym M` induced by `ρ`, as a representation by linear maps over the
invariant subalgebra `Sym(M)^G`: each `ρ g` fixes the invariants, so it is linear over them. Its
underlying maps are those of `Representation.symmetricAlgebra`. -/
noncomputable def symmetricAlgebraOverInvariants :
    Representation ρ.symmetricAlgebraInvariants G (SymmetricAlgebra R M) where
  toFun g :=
    { toFun := ρ.symmetricAlgebra g
      map_add' := map_add _
      map_smul' a p := by
        -- `g` fixes the invariant factor `a`.
        have ha := (ρ.mem_symmetricAlgebraInvariants a).1 a.property g
        simp only [symmetricAlgebra_apply] at ha ⊢
        simp only [Subalgebra.smul_def, smul_eq_mul, map_mul, ha, RingHom.id_apply] }
  map_one' := LinearMap.ext fun p ↦ by simp
  map_mul' g h := LinearMap.ext fun p ↦ by simp

/-- Over the invariant subalgebra, `g` acts on `Sym M` by `Representation.symmetricAlgebra`. -/
@[simp]
theorem symmetricAlgebraOverInvariants_apply (g : G) (p : SymmetricAlgebra R M) :
    ρ.symmetricAlgebraOverInvariants g p = ρ.symmetricAlgebra g p :=
  (rfl)

end CommSemiring

section Group

variable [CommSemiring R] [Group G] [AddCommMonoid M] [Module R M]
variable (ρ : Representation R G M)

/-- Passing to the symmetric algebra preserves the kernel: an element acts trivially on the
algebra exactly when it acts trivially on its degree-one generators. -/
@[simp]
theorem ker_symmetricAlgebra : ρ.symmetricAlgebra.ker = ρ.ker := by
  ext g
  simp only [MonoidHom.mem_ker]
  refine ⟨fun h ↦ LinearMap.ext fun m ↦ SymmetricAlgebra.ι_injective R M ?_, fun h ↦ ?_⟩
  · have hm := LinearMap.congr_fun h (SymmetricAlgebra.ι R M m)
    simpa [symmetricAlgebra_apply, SymmetricAlgebra.map_apply_ι] using hm
  · ext p
    simp [symmetricAlgebra_apply, h, Module.End.one_eq_id]

/-- The kernel of a representation acts trivially on its entire symmetric algebra. -/
theorem symmetricAlgebra_apply_of_mem_ker {g : G} (hg : g ∈ ρ.ker)
    (p : SymmetricAlgebra R M) : ρ.symmetricAlgebra g p = p := by
  have hg' : g ∈ ρ.symmetricAlgebra.ker := by rwa [ker_symmetricAlgebra]
  exact LinearMap.congr_fun (MonoidHom.mem_ker.mp hg') p

/-- The action of `G` on the symmetric algebra `Sym(M)` by algebra automorphisms extending `ρ`:
the bundled action `symmetricAlgebraMulSemiringAction`, packaged by Mathlib's
`MulSemiringAction.toAlgAut`. The element `g` acts by the algebra map induced by `ρ g`. -/
noncomputable def symmetricAlgebraAut :
    G →* (SymmetricAlgebra R M ≃ₐ[R] SymmetricAlgebra R M) :=
  letI := ρ.symmetricAlgebraMulSemiringAction
  haveI := ρ.smulCommClass_symmetricAlgebraMulSemiringAction
  MulSemiringAction.toAlgAut G R (SymmetricAlgebra R M)

/-- The automorphism of `Sym(M)` attached to `g` is the algebra map induced by `ρ g`. -/
@[simp]
theorem symmetricAlgebraAut_apply (g : G) (p : SymmetricAlgebra R M) :
    ρ.symmetricAlgebraAut g p = SymmetricAlgebra.map R (ρ g) p :=
  (rfl)

/-- As a linear map, the automorphism of `Sym(M)` attached to `g` is the action of `g` in the
induced representation `Representation.symmetricAlgebra`. -/
@[simp]
theorem toLinearMap_symmetricAlgebraAut (g : G) :
    (ρ.symmetricAlgebraAut g).toLinearMap = ρ.symmetricAlgebra g :=
  LinearMap.ext fun p ↦ by simp

/-- On degree one, the automorphism of `Sym(M)` attached to `g` is `ρ g`. -/
theorem symmetricAlgebraAut_ι (g : G) (m : M) :
    ρ.symmetricAlgebraAut g (SymmetricAlgebra.ι R M m) = SymmetricAlgebra.ι R M (ρ g m) := by
  simp

/-- The inverse of the automorphism of `Sym(M)` attached to `g` is the one attached to `g⁻¹`. -/
@[simp]
theorem symm_symmetricAlgebraAut (g : G) :
    (ρ.symmetricAlgebraAut g).symm = ρ.symmetricAlgebraAut g⁻¹ := by
  rw [map_inv, AlgEquiv.aut_inv]

/-- For a group, `Sym M` is an invariant extension of the invariant subalgebra under the bundled
action, so Mathlib's `Algebra.IsInvariant` API applies to it. This is Mathlib's instance for
`FixedPoints.subalgebra`, transported along `symmetricAlgebraInvariants_eq_fixedPoints`. -/
theorem isInvariant_symmetricAlgebraInvariants :
    letI := ρ.symmetricAlgebraMulSemiringAction
    Algebra.IsInvariant ρ.symmetricAlgebraInvariants (SymmetricAlgebra R M) G :=
  letI := ρ.symmetricAlgebraMulSemiringAction
  haveI := ρ.smulCommClass_symmetricAlgebraMulSemiringAction
  ρ.symmetricAlgebraInvariants_eq_fixedPoints ▸ inferInstance

/-- The invariants of the restriction of `ρ` to a subgroup `H` are the fixed points of `H` under
the bundled action of `G`, so Mathlib's `FixedPoints.subalgebra` API applies to them. -/
theorem symmetricAlgebraInvariants_comp_subtype (H : Subgroup G) :
    letI := ρ.symmetricAlgebraMulSemiringAction
    haveI := ρ.smulCommClass_symmetricAlgebraMulSemiringAction
    Representation.symmetricAlgebraInvariants (ρ.comp H.subtype) =
      FixedPoints.subalgebra R (SymmetricAlgebra R M) H := by
  let := ρ.symmetricAlgebraMulSemiringAction
  have := ρ.smulCommClass_symmetricAlgebraMulSemiringAction
  ext p
  simp [FixedPoints.mem_subalgebra, Subgroup.smul_def, symmetricAlgebraMulSemiringAction_smul,
    symmetricAlgebra_comp_apply]

/-- Contragredient symmetric-algebra invariants of `G` on `Sym(M*)` lie in the invariants of the
restriction to any subgroup `H ≤ G`. -/
theorem symmetricAlgebraInvariants_dual_le_comp_subtype (H : Subgroup G) :
    ρ.dual.symmetricAlgebraInvariants ≤ (dual (ρ.comp H.subtype)).symmetricAlgebraInvariants := by
  have h : dual (ρ.comp H.subtype) = ρ.dual.comp H.subtype := by ext; simp
  rw [h]
  exact ρ.dual.symmetricAlgebraInvariants_le_comp H.subtype

end Group

section CommRing

variable [CommRing R] [Group G] [AddCommMonoid M] [Module R M]
variable (ρ : Representation R G M)

/-- As a submodule, the invariant subalgebra is the module of invariants of the induced
representation on `Sym M`. -/
@[simp]
theorem toSubmodule_symmetricAlgebraInvariants :
    Subalgebra.toSubmodule ρ.symmetricAlgebraInvariants = ρ.symmetricAlgebra.invariants :=
  Submodule.ext fun p ↦
    (ρ.mem_symmetricAlgebraInvariants p).trans (ρ.symmetricAlgebra.mem_invariants p).symm

/-- An element of `Symⁿ M` is an invariant of the degree-`n` representation exactly when it lies
in the invariant subalgebra. -/
theorem mem_invariants_symmetricAlgebraHomogeneous_iff {n : ℕ} (p : homogeneousSubmodule R M n) :
    p ∈ (ρ.symmetricAlgebraHomogeneous n).invariants ↔
      (p : SymmetricAlgebra R M) ∈ ρ.symmetricAlgebraInvariants := by
  simp only [mem_invariants, mem_symmetricAlgebraInvariants, Subtype.ext_iff,
    coe_symmetricAlgebraHomogeneous_apply]

/-- The invariants of the action over the invariant subalgebra are the invariant subalgebra. -/
theorem mem_invariants_symmetricAlgebraOverInvariants_iff (p : SymmetricAlgebra R M) :
    p ∈ ρ.symmetricAlgebraOverInvariants.invariants ↔ p ∈ ρ.symmetricAlgebraInvariants := by
  simp [mem_invariants]

/-- The invariants of the degree-`n` representation are the degree-`n` part of the invariant
subalgebra. -/
theorem map_subtype_invariants_symmetricAlgebraHomogeneous (n : ℕ) :
    (ρ.symmetricAlgebraHomogeneous n).invariants.map (homogeneousSubmodule R M n).subtype =
      Subalgebra.toSubmodule ρ.symmetricAlgebraInvariants ⊓ homogeneousSubmodule R M n := by
  ext p
  simp only [Submodule.mem_map, Submodule.coe_subtype, Submodule.mem_inf,
    Subalgebra.mem_toSubmodule]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨(ρ.mem_invariants_symmetricAlgebraHomogeneous_iff q).1 hq, q.property⟩
  · rintro ⟨hp, hpn⟩
    exact ⟨⟨p, hpn⟩, (ρ.mem_invariants_symmetricAlgebraHomogeneous_iff ⟨p, hpn⟩).2 hp, rfl⟩

/-- The invariants of the degree-`n` representation have the dimension of the degree-`n` part of
the invariant subalgebra. -/
theorem finrank_invariants_symmetricAlgebraHomogeneous (n : ℕ) :
    Module.finrank R (ρ.symmetricAlgebraHomogeneous n).invariants =
      Module.finrank R
        ↥(Subalgebra.toSubmodule ρ.symmetricAlgebraInvariants ⊓ homogeneousSubmodule R M n) := by
  rw [← map_subtype_invariants_symmetricAlgebraHomogeneous, Submodule.finrank_map_subtype_eq]

/-- **Integrality over the invariants.** For a finite group, the symmetric algebra is integral
over the invariant subalgebra: each `p` is a root of the monic orbit polynomial
`∏ g, (X - g • p)`, whose coefficients are invariant. -/
instance isIntegral_symmetricAlgebraInvariants [Finite G] :
    Algebra.IsIntegral ρ.symmetricAlgebraInvariants (SymmetricAlgebra R M) :=
  letI := ρ.symmetricAlgebraMulSemiringAction
  haveI := ρ.isInvariant_symmetricAlgebraInvariants
  Algebra.IsInvariant.isIntegral _ _ G

end CommRing

section AddCommGroup

variable [CommRing R] [Group G] [AddCommGroup M] [Module R M] (ρ : Representation R G M)

/-- The invariants of the degree-one homogeneous component `Sym¹ M` identify linearly with `M^G`
via `homogeneousSubmoduleOneEquiv`. -/
noncomputable def invariantsSymmetricAlgebraHomogeneousOneEquiv :
    (ρ.symmetricAlgebraHomogeneous 1).invariants ≃ₗ[R] ρ.invariants where
  toFun p := ⟨homogeneousSubmoduleOneEquiv R M p.val, by
    rw [mem_invariants, ← ι_mem_symmetricAlgebraInvariants_iff,
      ι_homogeneousSubmoduleOneEquiv_apply]
    exact (ρ.mem_invariants_symmetricAlgebraHomogeneous_iff p.val).1 p.property⟩
  map_add' p q := Subtype.ext (map_add (homogeneousSubmoduleOneEquiv R M) p.val q.val)
  map_smul' r p := Subtype.ext (map_smul (homogeneousSubmoduleOneEquiv R M) r p.val)
  invFun m := ⟨(homogeneousSubmoduleOneEquiv R M).symm m.val, by
    rw [mem_invariants_symmetricAlgebraHomogeneous_iff, coe_homogeneousSubmoduleOneEquiv_symm_apply,
      ι_mem_symmetricAlgebraInvariants_iff]
    exact m.property⟩
  left_inv p := Subtype.ext ((homogeneousSubmoduleOneEquiv R M).symm_apply_apply p.val)
  right_inv m := Subtype.ext ((homogeneousSubmoduleOneEquiv R M).apply_symm_apply m.val)

/-- Applying `invariantsSymmetricAlgebraHomogeneousOneEquiv` applies
`homogeneousSubmoduleOneEquiv` to the underlying homogeneous element. -/
@[simp]
theorem coe_invariantsSymmetricAlgebraHomogeneousOneEquiv_apply
    (p : (ρ.symmetricAlgebraHomogeneous 1).invariants) :
    (ρ.invariantsSymmetricAlgebraHomogeneousOneEquiv p : M) =
      homogeneousSubmoduleOneEquiv R M p.val :=
  (rfl)

/-- Applying `invariantsSymmetricAlgebraHomogeneousOneEquiv.symm` applies
`(homogeneousSubmoduleOneEquiv R M).symm` to the underlying invariant vector. -/
@[simp]
theorem coe_invariantsSymmetricAlgebraHomogeneousOneEquiv_symm_apply
    (m : ρ.invariants) :
    (ρ.invariantsSymmetricAlgebraHomogeneousOneEquiv.symm m : homogeneousSubmodule R M 1) =
      (homogeneousSubmoduleOneEquiv R M).symm m.val :=
  (rfl)

/-- The invariants of `Sym¹ M` have the same rank as the linear invariants `M^G`. -/
@[simp]
theorem finrank_invariants_symmetricAlgebraHomogeneous_one :
    Module.finrank R (ρ.symmetricAlgebraHomogeneous 1).invariants =
      Module.finrank R ρ.invariants :=
  ρ.invariantsSymmetricAlgebraHomogeneousOneEquiv.finrank_eq

/-- The degree-one part of the invariant subalgebra has the same rank as `M^G`. -/
theorem finrank_symmetricAlgebraInvariants_inf_homogeneousSubmodule_one :
    Module.finrank R
        ↥(Subalgebra.toSubmodule ρ.symmetricAlgebraInvariants ⊓ homogeneousSubmodule R M 1) =
      Module.finrank R ρ.invariants := by
  rw [← ρ.finrank_invariants_symmetricAlgebraHomogeneous 1,
    ρ.finrank_invariants_symmetricAlgebraHomogeneous_one]

end AddCommGroup

end Representation
