/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.FiniteIndex
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ShortExact

/-!
# The cokernel of the unit of coinduction

For a subgroup `U` of a topological group `G` and a discrete `G`-module `M`, the unit of
coinduction `TauCeti.DiscreteCoind.unit G U M` embeds `M` into `Coind_U^G M` by its orbit maps,

```text
M ↪ Coind_U^G M,   m ↦ (x ↦ x • m).
```

This file builds its cokernel `Coind_U^G M ⧸ M` as a discrete `G`-module and the resulting short
exact sequence `0 → M → Coind_U^G M → Coind_U^G M ⧸ M → 0` of discrete `G`-modules. For `U = ⊥` it
is the sequence on which dimension shifting runs
(`TauCeti/RepresentationTheory/Homological/ContCohomology/DimensionShifting/Basic.lean`); for an
open subgroup `U` it feeds the reduction of finiteness of cohomology to an open subgroup.

## Main definitions

* `TauCeti.ContCohomology.CoindQuotient`: the discrete `G`-module `Coind_U^G M ⧸ M`, the
  cokernel of the unit of coinduction for a subgroup `U`, with projection
  `TauCeti.ContCohomology.CoindQuotient.mk`; homomorphisms out of `Coind_U^G M` that vanish on `M`
  descend by `TauCeti.ContCohomology.CoindQuotient.lift`, equivariant ones by
  `TauCeti.ContCohomology.CoindQuotient.liftHom`.
* `TauCeti.ContCohomology.coindShortExact`: the short exact sequence
  `0 → M → Coind_U^G M → Coind_U^G M ⧸ M → 0` of discrete `G`-modules.

## Main results

* `TauCeti.ContCohomology.CoindQuotient.addMonoidHom_ext_single`: for an open subgroup `U` of finite
  index, homomorphisms out of `Coind_U^G M ⧸ M` are determined by the classes of singles.
* `TauCeti.ContCohomology.CoindQuotient.smul_eq_self_of_forall_smul_eq_self`: a normal subgroup
  `U` acting trivially on `M` acts trivially on `Coind_U^G M ⧸ M`.
* `TauCeti.ContCohomology.CoindQuotient.smul_eq_self_of_natCard_eq_two`: a group of order two
  acting on `M` by the sign acts trivially on `Coind_U^G M ⧸ M`.
* `TauCeti.ContCohomology.precomp_coindShortExact_inclDistribMulActionHom_surjective`: every
  homomorphism out of `M` extends along the unit, so `coindShortExact` has a dual sequence.

## Implementation notes

As for `TauCeti.DiscreteCoind`, the quotient is a type synonym carrying the discrete topology; the
quotient topology inherited from `QuotientAddGroup` is not the one used for coefficients. Its
`G`-action is induced by the right-translation action on `Coind_U^G M`, which preserves the image
of `M` because the embedding is `G`-equivariant, and it is continuous because the stabilizer of a
class contains the open stabilizer of any representative.

Compactness of `G` makes the right-translation action on `Coind_U^G M` continuous. The underlying
quotient and its algebraic action do not require compactness, but its `ContinuousSMul` instance
does.
-/

public section

namespace TauCeti.ContCohomology

universe u v

variable (G : Type u) [Group G] [TopologicalSpace G] (U : Subgroup G)
  (M : Type v) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M]

section ContinuousMul

variable [ContinuousMul G]

/-- **The cokernel `Coind_U^G M ⧸ M` of the unit of coinduction**, the quotient of `Coind_U^G M`
by the image of the embedding `TauCeti.DiscreteCoind.unit G U M`, carrying the discrete topology.
For `U = ⊥` this is the dimension-shifting module `Coind_1^G M ⧸ M`. -/
@[expose] def CoindQuotient : Type _ :=
  DiscreteCoind G U M ⧸ (DiscreteCoind.unit G U M).toAddMonoidHom.range

namespace CoindQuotient

/-- `Coind_U^G M ⧸ M` is an additive group, as a quotient of `Coind_U^G M`. -/
instance : AddCommGroup (CoindQuotient G U M) :=
  inferInstanceAs
    (AddCommGroup (DiscreteCoind G U M ⧸ (DiscreteCoind.unit G U M).toAddMonoidHom.range))

/-- `Coind_U^G M ⧸ M` carries the discrete topology. -/
instance : TopologicalSpace (CoindQuotient G U M) := ⊥

/-- The topology on `Coind_U^G M ⧸ M` is discrete. -/
instance : DiscreteTopology (CoindQuotient G U M) := ⟨rfl⟩

/-- The projection `Coind_U^G M → Coind_U^G M ⧸ M`. -/
@[expose] def mk : DiscreteCoind G U M →+ CoindQuotient G U M := QuotientAddGroup.mk' _

variable {G U M}

/-- The projection `Coind_U^G M → Coind_U^G M ⧸ M` is surjective. -/
theorem mk_surjective : Function.Surjective (mk G U M) := QuotientAddGroup.mk'_surjective _

/-- A coinduced element dies in the quotient exactly when it is in the image of the unit. -/
@[simp]
theorem mk_eq_zero_iff {f : DiscreteCoind G U M} :
    mk G U M f = 0 ↔ f ∈ (DiscreteCoind.unit G U M).toAddMonoidHom.range :=
  QuotientAddGroup.eq_zero_iff f

/-- The image of `M` dies in the quotient. -/
@[simp]
theorem mk_unit (m : M) : mk G U M (DiscreteCoind.unit G U M m) = 0 :=
  mk_eq_zero_iff.2 ⟨m, rfl⟩

section Lift

variable {N : Type*} [AddMonoid N]

/-- **The universal property of `Coind_U^G M ⧸ M`**: an additive homomorphism out of
`Coind_U^G M` that vanishes on the image of `M` descends to the quotient. -/
def lift (f : DiscreteCoind G U M →+ N) (hf : ∀ m : M, f (DiscreteCoind.unit G U M m) = 0) :
    CoindQuotient G U M →+ N :=
  QuotientAddGroup.lift _ f <| by
    rintro _ ⟨m, rfl⟩
    exact hf m

@[simp]
theorem lift_mk (f : DiscreteCoind G U M →+ N)
    (hf : ∀ m : M, f (DiscreteCoind.unit G U M m) = 0) (a : DiscreteCoind G U M) :
    lift f hf (mk G U M a) = f a := (rfl)

/-- Additive homomorphisms out of `Coind_U^G M ⧸ M` agree when they agree on the classes of all
coinduced elements. -/
@[ext]
theorem addMonoidHom_ext {f f' : CoindQuotient G U M →+ N}
    (h : f.comp (mk G U M) = f'.comp (mk G U M)) : f = f' :=
  QuotientAddGroup.addMonoidHom_ext _ h

/-- **Additive homomorphisms out of `Coind_U^G M ⧸ M` are determined by the classes of singles**,
for an open subgroup `U` of finite index. -/
theorem addMonoidHom_ext_single {N : Type*} [AddCommMonoid N] [U.FiniteIndex]
    (hU : IsOpen (U : Set G)) {f f' : CoindQuotient G U M →+ N}
    (h : ∀ (g : G) (m : M), f (mk G U M (DiscreteCoind.single G U M hU g m)) =
      f' (mk G U M (DiscreteCoind.single G U M hU g m))) : f = f' :=
  addMonoidHom_ext (DiscreteCoind.addMonoidHom_ext_single hU h)

end Lift

/-- `Coind_G^G M ⧸ M` is trivial. -/
instance : Subsingleton (CoindQuotient G ⊤ M) := by
  refine subsingleton_of_forall_eq 0 fun q => ?_
  obtain ⟨f, rfl⟩ := mk_surjective q
  -- a coinduced function for the whole group is the orbit map of its value at `1`
  refine mk_eq_zero_iff.2 ⟨f 1, DiscreteCoind.ext fun g => ?_⟩
  simpa [Subgroup.smul_def] using (DiscreteCoind.apply_coe f (⟨g, trivial⟩ : (⊤ : Subgroup G))).symm

/-- Induction on `Coind_U^G M ⧸ M`: a property of the classes of all coinduced elements holds for
every element of the quotient. -/
@[elab_as_elim]
theorem induction_on {motive : CoindQuotient G U M → Prop}
    (q : CoindQuotient G U M) (h : ∀ f : DiscreteCoind G U M, motive (mk G U M f)) :
    motive q :=
  QuotientAddGroup.induction_on q h

/-- `Coind_U^G M ⧸ M` is finite when `Coind_U^G M` is. -/
instance [Finite (DiscreteCoind G U M)] : Finite (CoindQuotient G U M) :=
  Finite.of_surjective _ mk_surjective

/-- Right translation on `Coind_U^G M`, descended to the quotient; the image of `M` is preserved
because the embedding is equivariant. -/
instance : DistribMulAction G (CoindQuotient G U M) where
  smul g := QuotientAddGroup.map _ _ (DistribSMul.toAddMonoidHom (DiscreteCoind G U M) g) <| by
    rintro _ ⟨m, rfl⟩
    exact ⟨g • m, _root_.map_smul (DiscreteCoind.unit G U M) g m⟩
  one_smul q := induction_on q fun f => congrArg (mk G U M) (one_smul G f)
  mul_smul g h q := induction_on q fun f => congrArg (mk G U M) (mul_smul g h f)
  smul_zero g := map_zero (QuotientAddGroup.map _ _ _ _)
  smul_add g := map_add (QuotientAddGroup.map _ _ _ _)

/-- The projection is `G`-equivariant. -/
@[simp]
theorem mk_smul (g : G) (f : DiscreteCoind G U M) : mk G U M (g • f) = g • mk G U M f := (rfl)

/-- **A normal subgroup acting trivially on `M` acts trivially on `Coind_U^G M ⧸ M`**, as it does on
`Coind_U^G M` (`TauCeti.DiscreteCoind.smul_eq_self_of_forall_smul_eq_self`). -/
theorem smul_eq_self_of_forall_smul_eq_self [U.Normal] (htriv : ∀ (u : U) (m : M), u • m = m)
    {g : G} (hg : g ∈ U) (q : CoindQuotient G U M) : g • q = q := by
  induction q using induction_on with
  | h f => rw [← mk_smul, DiscreteCoind.smul_eq_self_of_forall_smul_eq_self htriv hg f]

/-- **A group of order two acting on `M` by the sign acts trivially on `Coind_U^G M ⧸ M`**: if `g`
is the nontrivial element, then `g • f - f` is the image of `f g - f 1` under the unit. -/
theorem smul_eq_self_of_natCard_eq_two (hG : Nat.card G = 2)
    (hneg : ∀ g : G, g ≠ 1 → ∀ m : M, g • m = -m) (g : G) (q : CoindQuotient G U M) :
    g • q = q := by
  by_cases hg : g = 1
  · rw [hg, one_smul]
  have hG' (h : G) : h = 1 ∨ h = g := by
    obtain ⟨x, -, huniq⟩ := (Nat.card_eq_two_iff' 1).1 hG
    exact or_iff_not_imp_left.2 fun h1 => (huniq h h1).trans (huniq g hg).symm
  have hgg : g * g = 1 := (hG' (g * g)).resolve_right fun h => hg (mul_eq_left.1 h)
  obtain ⟨f, rfl⟩ := mk_surjective q
  rw [← mk_smul, ← sub_eq_zero, ← map_sub, mk_eq_zero_iff]
  refine ⟨f g - f 1, DiscreteCoind.ext fun h => (DiscreteCoind.unit_apply _ h).trans ?_⟩
  rw [DiscreteCoind.coe_sub, Pi.sub_apply, DiscreteCoind.coe_smul]
  obtain rfl | rfl := hG' h
  · rw [one_smul, one_mul]
  · rw [hneg _ hg, neg_sub, hgg]

end CoindQuotient

/-- **The short exact sequence `0 → M → Coind_U^G M → Coind_U^G M ⧸ M → 0`** of discrete
`G`-modules given by the unit of coinduction. For `U = ⊥` it is the sequence on which dimension
shifting runs. -/
def coindShortExact :
    DiscreteShortExact G M (DiscreteCoind G U M) (CoindQuotient G U M) where
  incl := (DiscreteCoind.unit G U M).toAddMonoidHom
  proj := CoindQuotient.mk G U M
  incl_equivariant g m := _root_.map_smul (DiscreteCoind.unit G U M) g m
  proj_equivariant := CoindQuotient.mk_smul
  incl_injective := DiscreteCoind.unit_injective
  proj_surjective := CoindQuotient.mk_surjective
  exact _ := CoindQuotient.mk_eq_zero_iff

/-- The first map of the short exact sequence of the unit is the unit `M → Coind_U^G M`. -/
@[simp]
theorem coindShortExact_incl :
    (coindShortExact G U M).incl = (DiscreteCoind.unit G U M).toAddMonoidHom := (rfl)

/-- The second map of the short exact sequence of the unit is the projection `Coind_U^G M →
Coind_U^G M ⧸ M`. -/
@[simp]
theorem coindShortExact_proj :
    (coindShortExact G U M).proj = CoindQuotient.mk G U M := (rfl)

namespace CoindQuotient

variable {G U M}

/-- **The universal property of `Coind_U^G M ⧸ M`** for equivariant homomorphisms: a homomorphism
of `G`-modules out of `Coind_U^G M` that vanishes on the image of `M` descends to the quotient. -/
def liftHom {N : Type*} [AddMonoid N] [DistribMulAction G N] (f : DiscreteCoind G U M →+[G] N)
    (hf : ∀ m : M, f (DiscreteCoind.unit G U M m) = 0) : CoindQuotient G U M →+[G] N :=
  { lift (f : DiscreteCoind G U M →+ N) hf with
    map_smul' := fun g q => induction_on q (_root_.map_smul f g) }

@[simp]
theorem liftHom_mk {N : Type*} [AddMonoid N] [DistribMulAction G N]
    (f : DiscreteCoind G U M →+[G] N) (hf : ∀ m : M, f (DiscreteCoind.unit G U M m) = 0)
    (a : DiscreteCoind G U M) : liftHom f hf (mk G U M a) = f a := (rfl)

/-- Equivariant homomorphisms out of `Coind_U^G M ⧸ M` agree when their composites with the
projection from `Coind_U^G M` do. -/
@[ext]
theorem hom_ext {N : Type*} [AddMonoid N] [DistribMulAction G N]
    {f f' : CoindQuotient G U M →+[G] N}
    (h : f.comp (coindShortExact G U M).projDistribMulActionHom =
      f'.comp (coindShortExact G U M).projDistribMulActionHom) : f = f' :=
  DistribMulActionHom.ext fun q => induction_on q fun a => by
    simpa only [DistribMulActionHom.comp_apply, DiscreteShortExact.projDistribMulActionHom_apply,
      coindShortExact_proj] using DFunLike.congr_fun h a

end CoindQuotient

/-- **Homomorphisms out of `M` extend along the unit of coinduction**: precomposition with the
inclusion of `coindShortExact` is surjective on internal homs into any `N`, since `φ : M →+ N`
extends to `Coind_U^G M` as `f ↦ φ (f 1)`. So the dual sequence of `coindShortExact`
(`TauCeti.ContCohomology.DiscreteShortExact.dual`) exists for all coefficients. -/
theorem precomp_coindShortExact_inclDistribMulActionHom_surjective {N : Type*} [AddCommGroup N]
    [DistribMulAction G N] :
    Function.Surjective
      (InternalHom.precomp G (coindShortExact G U M).inclDistribMulActionHom (N := N)) :=
  InternalHom.precomp_surjective_of_forall_exists_comp_eq fun φ =>
    ⟨φ.comp (DiscreteCoind.eval G U M), AddMonoidHom.ext fun m => by simp⟩

end ContinuousMul

variable {G U M} in
/-- The action on the quotient is continuous: the stabilizer of a class contains the stabilizer of
any representative, which is open. -/
instance CoindQuotient.instContinuousSMul [IsTopologicalGroup G] [CompactSpace G] :
    ContinuousSMul G (CoindQuotient G U M) := by
  refine continuousSMul_iff_stabilizer_isOpen.2 fun q => ?_
  obtain ⟨f, rfl⟩ := CoindQuotient.mk_surjective q
  refine Subgroup.isOpen_mono (fun g hg => ?_) (stabilizer_isOpen G f)
  rw [MulAction.mem_stabilizer_iff] at hg ⊢
  rw [← CoindQuotient.mk_smul, hg]

end TauCeti.ContCohomology
