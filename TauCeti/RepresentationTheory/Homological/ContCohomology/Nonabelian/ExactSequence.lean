/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.InvariantCosets

/-!
# The exact sequence of continuous nonabelian first cohomology

Let a topological group `G` act on topological groups `A'`, `A` and `A''`, and let

`1 → A' → A → A'' → 1`

be a short exact sequence of `G`-groups given by continuous `G`-equivariant homomorphisms
`i : A' →ₜ* A` and `p : A →ₜ* A''`, with `i` a topological embedding and `p` surjective
(`TauCeti.NonabelianH1.IsGroupExtension`). The prototype is a `G`-stable normal subgroup `A'` of
`A`, with the subspace topology, and the quotient `A'' = A ⧸ A'`. This file proves that the
sequence of pointed sets

`1 → A'ᴳ → Aᴳ → A''ᴳ → H¹(G, A') → H¹(G, A) → H¹(G, A'')`

is exact, and describes the fibres of `H¹(G, A') → H¹(G, A)`, which in the nonabelian setting are
not determined by the kernel.

The group `A''ᴳ` of fixed points acts on `H¹(G, A')`: for `c ∈ A''ᴳ` lifted to `b ∈ A`, the
cocycle `f` goes to the cocycle `g ↦ b * f g * (g • b)⁻¹`, which takes values in `A'` because
`p b` is fixed by `G`. The class of the result does not depend on the lift. The connecting map
`A''ᴳ → H¹(G, A')` sends `c` to the class of `g ↦ b⁻¹ * g • b`, the image of the base point under
`c⁻¹`.

* At `A''ᴳ`: the class `δ c` is the base point exactly when `c` lifts to `Aᴳ`; more generally the
  fibres of `δ` are the orbits of `Aᴳ` acting on `A''ᴳ` through `p`.
* At `H¹(G, A')`: two classes have the same image in `H¹(G, A)` exactly when they lie in one
  `A''ᴳ`-orbit. In particular the kernel of `H¹(G, A') → H¹(G, A)` is the image of the connecting
  map, the orbit of the base point.
* At `H¹(G, A)`: a class maps to the base point of `H¹(G, A'')` exactly when it comes from
  `H¹(G, A')`.

Together these identify the quotient of `H¹(G, A')` by the action of `A''ᴳ` with the neutral fibre
of `H¹(G, A) → H¹(G, A'')` (`TauCeti.NonabelianH1.IsGroupExtension.orbitRelQuotientEquiv`).
The other fibres of that map are described by twisting in
`TauCeti/RepresentationTheory/Homological/ContCohomology/Nonabelian/Fiber.lean`.

## Main definitions

* `TauCeti.NonabelianH1.IsGroupExtension G i p`: `1 → A' → A → A'' → 1` is a short exact
  sequence of topological `G`-groups.
* `TauCeti.NonabelianH1.IsGroupExtension.mulAction`: the action of `A''ᴳ` on `H¹(G, A')`.
* `TauCeti.NonabelianH1.IsGroupExtension.connecting`: the connecting map `A''ᴳ → H¹(G, A')`.
* `TauCeti.NonabelianH1.IsGroupExtension.orbitRelQuotientEquiv`: the orbits of `A''ᴳ` on
  `H¹(G, A')` are in bijection with the neutral fibre of `H¹(G, A) → H¹(G, A'')`.

## Main results

* `TauCeti.NonabelianH1.IsGroupExtension.apply_eq_one_iff_exists_mem_fixedPoints`: exactness at
  `Aᴳ`.
* `TauCeti.NonabelianH1.IsGroupExtension.connecting_eq_one_iff`: exactness at `A''ᴳ`.
* `TauCeti.NonabelianH1.IsGroupExtension.exists_mem_fixedPoints_apply_eq`: if `H¹(G, A')` is
  trivial, a fixed point of `A''` lifts to a fixed point of `A` as soon as some lift `b` has
  continuous orbit map `g ↦ g • b`; the action on `A` need not be continuous.
* `TauCeti.NonabelianH1.IsGroupExtension.connecting_eq_connecting_iff`: the fibres of the
  connecting map are the `Aᴳ`-orbits.
* `TauCeti.NonabelianH1.IsGroupExtension.map_eq_map_iff`: the fibres of
  `H¹(G, A') → H¹(G, A)` are the `A''ᴳ`-orbits.
* `TauCeti.NonabelianH1.IsGroupExtension.map_eq_one_iff_mem_range_connecting`: exactness at
  `H¹(G, A')`.
* `TauCeti.NonabelianH1.IsGroupExtension.map_eq_one_iff_mem_range_map`: exactness at `H¹(G, A)`.
* `TauCeti.NonabelianH1.IsGroupExtension.subsingleton_nonabelianH1`: `H¹(G, A)` is trivial when
  `H¹(G, A')` and `H¹(G, A'')` are trivial.
* `TauCeti.NonabelianH1.IsGroupExtension.compatible_left_of_comp`,
  `TauCeti.NonabelianH1.IsGroupExtension.compatible_right_of_comp`: in a morphism of extensions
  over `ψ : G' → G`, the maps of kernels and of quotients are compatible with `ψ` when the middle
  map is.
* `TauCeti.NonabelianH1.IsGroupExtension.map_connecting`: the connecting map is natural in a
  morphism of extensions over a continuous homomorphism `ψ : G' →ₜ* G`.
* `TauCeti.NonabelianH1.IsGroupExtension.eq_one_of_forall_map_eq_one`: a local-global principle
  for `H¹(G, A)`, for a family of continuous homomorphisms `ψ_v : G_v →ₜ* G` and morphisms into
  extensions of `G_v`-groups, from local-global data on `A'` and `A''`.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.5.5, the cohomology exact sequence associated
  to a normal subgroup `A` of `B`, and the action of `H⁰(G, C)` on `H¹(G, A)`.
* J. S. Milne, *Introduction to Shimura varieties*, 2017, Lemma 8.20, the local-global argument
  of `TauCeti.NonabelianH1.IsGroupExtension.eq_one_of_forall_map_eq_one`.
-/

public section

open Topology

namespace TauCeti

namespace NonabelianH1

variable {G A' A A'' : Type*} [Group G]
  [Group A'] [TopologicalSpace A'] [MulDistribMulAction G A']
  [Group A] [TopologicalSpace A] [MulDistribMulAction G A]
  [Group A''] [TopologicalSpace A''] [MulDistribMulAction G A'']

variable (G) in
/-- The sequence `1 → A' → A → A'' → 1` of topological `G`-groups given by `i` and `p` is a short
exact sequence: both maps are `G`-equivariant, `i` is a topological embedding, `p` is surjective,
and the image of `i` is the kernel of `p`. -/
structure IsGroupExtension (i : A' →ₜ* A) (p : A →ₜ* A'') : Prop where
  /-- The map `i : A' → A` is `G`-equivariant. -/
  map_smul_left (g : G) (a : A') : i (g • a) = g • i a
  /-- The map `p : A → A''` is `G`-equivariant. -/
  map_smul_right (g : G) (a : A) : p (g • a) = g • p a
  /-- The map `i : A' → A` is a topological embedding. -/
  isEmbedding : IsEmbedding i
  /-- The map `p : A → A''` is surjective. -/
  surjective : Function.Surjective p
  /-- The image of `i` is the kernel of `p`. -/
  mulExact : Function.MulExact i p

namespace IsGroupExtension

/-- A normal subgroup with the restricted action and its quotient form an extension of
`G`-groups for the subspace and quotient topologies. -/
theorem quotient {N : Subgroup A} [N.Normal] [MulDistribMulAction G N]
    [MulAction.QuotientAction G N] (hN : ∀ (g : G) (x : N), ↑(g • x) = g • (x : A)) :
    IsGroupExtension G (ContinuousMonoidHom.subgroupSubtype N) (QuotientTopGroup.mk N) where
  map_smul_left := hN
  map_smul_right g x := (MulAction.Quotient.smul_mk N g x).symm
  isEmbedding := IsEmbedding.subtypeVal
  surjective := QuotientGroup.mk_surjective
  mulExact x := by simp [Set.mem_range, QuotientGroup.eq_one_iff]

variable {i : A' →ₜ* A} {p : A →ₜ* A''} (hE : IsGroupExtension G i p)

include hE

/-- The kernel of a group extension may be replaced by an equivariantly and topologically isomorphic
group. -/
theorem comp_continuousMulEquiv {B' : Type*} [Group B'] [TopologicalSpace B']
    [MulDistribMulAction G B'] (e : B' ≃ₜ* A') (he : ∀ (g : G) (b : B'), e (g • b) = g • e b) :
    IsGroupExtension G (i.comp e.toContinuousMonoidHom) p where
  map_smul_left g b := by simp [he, hE.map_smul_left]
  map_smul_right := hE.map_smul_right
  isEmbedding := hE.isEmbedding.comp e.toHomeomorph.isEmbedding
  surjective := hE.surjective
  mulExact a := (hE.mulExact a).trans <| by simp [e.surjective.exists]

/-- **Exactness at `Aᴳ`**: a fixed point of `A` maps to `1` in `A''` exactly when it comes from a
fixed point of `A'`. Since `i` is injective, `A'ᴳ → Aᴳ` is injective as well. -/
theorem apply_eq_one_iff_exists_mem_fixedPoints {a : A} (ha : a ∈ FixedPoints.subgroup G A) :
    p a = 1 ↔ ∃ a' ∈ FixedPoints.subgroup G A', i a' = a := by
  refine ⟨fun h ↦ ?_, fun ⟨a', _, ha'⟩ ↦ ha' ▸ hE.mulExact.apply_apply_eq_one a'⟩
  obtain ⟨a', rfl⟩ := (hE.mulExact a).mp h
  exact ⟨a', fun g ↦ hE.isEmbedding.injective (by rw [hE.map_smul_left, ha g]), rfl⟩

/-- The lift to `A` of a fixed point of `A''`, chosen by surjectivity of `p`. -/
private noncomputable def liftFixed (c : FixedPoints.subgroup G A'') : A :=
  (hE.surjective c).choose

private theorem apply_liftFixed (c : FixedPoints.subgroup G A'') : p (hE.liftFixed c) = c :=
  (hE.surjective c).choose_spec

private theorem apply_liftFixed_mem (c : FixedPoints.subgroup G A'') :
    p (hE.liftFixed c) ∈ FixedPoints.subgroup G A'' :=
  hE.apply_liftFixed c ▸ c.property

variable {G' B' B B'' : Type*} [Group G']
  [Group B'] [TopologicalSpace B'] [MulDistribMulAction G' B']
  [Group B] [TopologicalSpace B] [MulDistribMulAction G' B]
  [Group B''] [TopologicalSpace B''] [MulDistribMulAction G' B''] {j : B' →ₜ* B} {q : B →ₜ* B''}

/-- In a morphism `(φ', φ, φ'')` from `1 → A' → A → A'' → 1` to an extension
`1 → B' → B → B'' → 1` of `G'`-groups over `ψ : G' → G`, the map `φ'` of kernels is compatible
with `ψ` when `φ` is: this follows from `j ∘ φ' = φ ∘ i` because `j` is injective. -/
theorem compatible_left_of_comp (hE' : IsGroupExtension G' j q) {ψ : G' → G}
    {φ' : A' →ₜ* B'} {φ : A →ₜ* B} (hφ : ∀ (g : G') (a : A), φ (ψ g • a) = g • φ a)
    (hi : j.comp φ' = φ.comp i) (g : G') (a : A') : φ' (ψ g • a) = g • φ' a := by
  have hia (x : A') : j (φ' x) = φ (i x) := by simpa using DFunLike.congr_fun hi x
  refine hE'.isEmbedding.injective ?_
  rw [hE'.map_smul_left, hia, hia, hE.map_smul_left, hφ]

/-- In a morphism `(φ', φ, φ'')` from `1 → A' → A → A'' → 1` to an extension
`1 → B' → B → B'' → 1` of `G'`-groups over `ψ : G' → G`, the map `φ''` of quotients is compatible
with `ψ` when `φ` is: this follows from `q ∘ φ = φ'' ∘ p` because `p` is surjective. -/
theorem compatible_right_of_comp (hE' : IsGroupExtension G' j q) {ψ : G' → G}
    {φ : A →ₜ* B} {φ'' : A'' →ₜ* B''} (hφ : ∀ (g : G') (a : A), φ (ψ g • a) = g • φ a)
    (hp : q.comp φ = φ''.comp p) (g : G') (a : A'') : φ'' (ψ g • a) = g • φ'' a := by
  have hpa (x : A) : φ'' (p x) = q (φ x) := by simpa using (DFunLike.congr_fun hp x).symm
  obtain ⟨b, rfl⟩ := hE.surjective a
  rw [← hE.map_smul_right, hpa, hpa, hφ, hE'.map_smul_right]

variable [TopologicalSpace G]

/-- The equivariance of `i`, stated as the compatibility of the pair
`(ContinuousMonoidHom.id G, i)` taken by `TauCeti.NonabelianH1.map`. -/
theorem compatible_left (g : G) (a : A') : i (ContinuousMonoidHom.id G g • a) = g • i a :=
  hE.map_smul_left g a

/-- The equivariance of `p`, stated as the compatibility of the pair
`(ContinuousMonoidHom.id G, p)` taken by `TauCeti.NonabelianH1.map`. -/
theorem compatible_right (g : G) (a : A) : p (ContinuousMonoidHom.id G g • a) = g • p a :=
  hE.map_smul_right g a

section Action

variable [ContinuousMul A] [ContinuousSMul G A]

/-- The cocycle `g ↦ b * f g * (g • b)⁻¹` of `A'`, for `b : A` whose image in `A''` is fixed by
`G`; its values lie in `A'` because they map to `p b * (g • p b)⁻¹ = 1`. -/
private noncomputable def smulCocycle (b : A) (hb : p b ∈ FixedPoints.subgroup G A'')
    (f : Cocycle G A') : Cocycle G A' :=
  ((f.map (ContinuousMonoidHom.id G) i hE.compatible_left).twist b⁻¹).liftOfMemRange i
    hE.isEmbedding hE.compatible_left fun g ↦ (hE.mulExact _).mp <| by
      simp [hE.map_smul_right, hb g, hE.mulExact.apply_apply_eq_one]

private theorem apply_smulCocycle (b : A) (hb : p b ∈ FixedPoints.subgroup G A'')
    (f : Cocycle G A') (g : G) :
    i (hE.smulCocycle b hb f g) = b * i (f g) * (g • b)⁻¹ := by
  simp [smulCocycle]

/-- The class of `hE.smulCocycle b hb f` depends only on `p b` and on the class of `f`. -/
private theorem mk_smulCocycle_eq {b b' : A} (hb : p b ∈ FixedPoints.subgroup G A'')
    (hb' : p b' ∈ FixedPoints.subgroup G A'') (hbb' : p b = p b') {f f' : Cocycle G A'}
    (hff' : NonabelianH1.mk f = NonabelianH1.mk f') :
    NonabelianH1.mk (hE.smulCocycle b hb f) = NonabelianH1.mk (hE.smulCocycle b' hb' f') := by
  obtain ⟨a, ha⟩ := mk_eq_mk_iff.mp hff'
  -- The conjugate of `i a * b'⁻¹ * b ∈ ker p` by `b` lies in the kernel of `p`, hence in `A'`.
  obtain ⟨x, hx⟩ := (hE.mulExact (b * (i a * b'⁻¹ * b) * b⁻¹)).mp <| by
    simp [hbb', hE.mulExact.apply_apply_eq_one]
  refine mk_eq_mk_iff.mpr ⟨x, fun g ↦ hE.isEmbedding.injective ?_⟩
  simp only [_root_.map_mul, _root_.map_inv, hE.map_smul_left, hx, hE.apply_smulCocycle, ha,
    smul_mul', smul_inv']
  group

/-- The **action of `A''ᴳ` on `H¹(G, A')`**: an element `c` fixed by `G`, lifted to `b ∈ A`, sends
the class of a cocycle `f` to the class of `g ↦ b * f g * (g • b)⁻¹`
(`TauCeti.NonabelianH1.IsGroupExtension.smul_mk_eq`). The class does not depend on the lift. -/
noncomputable def smul (c : FixedPoints.subgroup G A'') (x : NonabelianH1 G A') :
    NonabelianH1 G A' :=
  lift (fun f ↦ NonabelianH1.mk (hE.smulCocycle _ (hE.apply_liftFixed_mem c) f))
    (fun _ _ h ↦ hE.mk_smulCocycle_eq _ _ rfl (mk_eq_mk_iff.mpr (Cocycle.equiv_iff.mp h))) x

private theorem smul_mk {c : FixedPoints.subgroup G A''} {b : A} (hb : p b = c)
    (f : Cocycle G A') :
    hE.smul c (NonabelianH1.mk f) = NonabelianH1.mk (hE.smulCocycle b (hb ▸ c.property) f) := by
  rw [smul, lift_mk]
  exact hE.mk_smulCocycle_eq _ _ (by rw [apply_liftFixed, hb]) rfl

/-- The action of `c ∈ A''ᴳ` on the class of a cocycle `f`: for any lift `b` of `c` to `A`, the
result is the class of any cocycle `f'` with `f' g = b * f g * (g • b)⁻¹` in `A`. -/
theorem smul_mk_eq {c : FixedPoints.subgroup G A''} {b : A} (hb : p b = c) {f f' : Cocycle G A'}
    (hf' : ∀ g, i (f' g) = b * i (f g) * (g • b)⁻¹) :
    hE.smul c (NonabelianH1.mk f) = NonabelianH1.mk f' :=
  (hE.smul_mk hb f).trans <| congrArg NonabelianH1.mk <| Cocycle.ext fun g ↦
    hE.isEmbedding.injective <| by rw [apply_smulCocycle, hf']

/-- The identity of `A''ᴳ` acts trivially on `H¹(G, A')`. -/
@[simp]
protected theorem one_smul (x : NonabelianH1 G A') : hE.smul 1 x = x := by
  induction x using induction_on with | mk f =>
  exact hE.smul_mk_eq (b := 1) (by simp) fun g ↦ by simp

/-- The action of `A''ᴳ` on `H¹(G, A')` is compatible with multiplication. -/
protected theorem mul_smul (c c' : FixedPoints.subgroup G A'') (x : NonabelianH1 G A') :
    hE.smul (c * c') x = hE.smul c (hE.smul c' x) := by
  induction x using induction_on with | mk f =>
  rw [hE.smul_mk (hE.apply_liftFixed c'), hE.smul_mk (hE.apply_liftFixed c)]
  exact hE.smul_mk_eq (b := hE.liftFixed c * hE.liftFixed c')
    (f' := hE.smulCocycle _ (hE.apply_liftFixed_mem c)
      (hE.smulCocycle _ (hE.apply_liftFixed_mem c') f))
    (by simp [apply_liftFixed]) fun g ↦ by
      simp only [apply_smulCocycle, smul_mul', mul_inv_rev, mul_assoc]

/-- Acting by `c⁻¹` and then by `c` is the identity on `H¹(G, A')`. -/
@[simp]
protected theorem smul_inv_smul (c : FixedPoints.subgroup G A'') (x : NonabelianH1 G A') :
    hE.smul c (hE.smul c⁻¹ x) = x := by
  rw [← hE.mul_smul, mul_inv_cancel, hE.one_smul]

/-- Acting by `c` and then by `c⁻¹` is the identity on `H¹(G, A')`. -/
@[simp]
protected theorem inv_smul_smul (c : FixedPoints.subgroup G A'') (x : NonabelianH1 G A') :
    hE.smul c⁻¹ (hE.smul c x) = x := by
  rw [← hE.mul_smul, inv_mul_cancel, hE.one_smul]

/-- The action of `A''ᴳ` on `H¹(G, A')` by `TauCeti.NonabelianH1.IsGroupExtension.smul`, as a
`MulAction`. -/
@[reducible] noncomputable def mulAction :
    MulAction (FixedPoints.subgroup G A'') (NonabelianH1 G A') where
  smul := hE.smul
  one_smul := hE.one_smul
  mul_smul := hE.mul_smul

/-- The scalar action of `TauCeti.NonabelianH1.IsGroupExtension.mulAction` is
`TauCeti.NonabelianH1.IsGroupExtension.smul`. -/
@[simp]
theorem mulAction_smul_def (c : FixedPoints.subgroup G A'') (x : NonabelianH1 G A') :
    letI := hE.mulAction
    c • x = hE.smul c x :=
  (rfl)

/-- The **connecting map** `A''ᴳ → H¹(G, A')`: an element `c` fixed by `G`, lifted to `b ∈ A`, goes
to the class of the cocycle `g ↦ b⁻¹ * g • b`
(`TauCeti.NonabelianH1.IsGroupExtension.connecting_eq_mk`). It is the image of the base point
under `c⁻¹`. -/
noncomputable def connecting (c : FixedPoints.subgroup G A'') : NonabelianH1 G A' :=
  hE.smul c⁻¹ 1

/-- The connecting map sends `c` to the image of the base point under `c⁻¹`. -/
theorem connecting_eq_smul (c : FixedPoints.subgroup G A'') : hE.connecting c = hE.smul c⁻¹ 1 :=
  (rfl)

/-- The connecting map in terms of a lift: if `b ∈ A` lifts `c`, then `δ c` is the class of any
cocycle `f` of `A'` with `f g = b⁻¹ * g • b` in `A`. -/
theorem connecting_eq_mk {c : FixedPoints.subgroup G A''} {b : A} (hb : p b = c)
    {f : Cocycle G A'} (hf : ∀ g, i (f g) = b⁻¹ * g • b) : hE.connecting c = NonabelianH1.mk f :=
  hE.smul_mk_eq (b := b⁻¹) (by simp [hb]) fun g ↦ by simp [hf]

/-- The connecting map preserves the base point. -/
@[simp]
theorem connecting_one : hE.connecting 1 = 1 :=
  (hE.connecting_eq_mk (b := 1) (by simp) (f := 1) fun g ↦ by simp).trans mk_one

/-- The connecting map sends `c` to the class of the connecting cocycle of a lift `b` of `c`. -/
private theorem exists_connecting_eq_mk (c : FixedPoints.subgroup G A'') :
    ∃ b : A, p b = c ∧ ∃ hmem : ∀ g : G, b⁻¹ * g • b ∈ Set.range i, hE.connecting c =
      NonabelianH1.mk (Cocycle.connecting hE.compatible_left hE.isEmbedding b hmem) := by
  obtain ⟨b, hb⟩ := hE.surjective c
  have hmem : ∀ g : G, b⁻¹ * g • b ∈ Set.range i := fun g ↦
    (hE.mulExact _).mp <| by simp [hE.map_smul_right, hb, c.property g]
  exact ⟨b, hb, hmem,
    hE.connecting_eq_mk hb (Cocycle.apply_connecting hE.compatible_left hE.isEmbedding hmem)⟩

/-- **Exactness at `A''ᴳ`**: the connecting map sends `c` to the base point exactly when `c` lifts
to a fixed point of `A`. -/
theorem connecting_eq_one_iff {c : FixedPoints.subgroup G A''} :
    hE.connecting c = 1 ↔ ∃ a ∈ FixedPoints.subgroup G A, p a = c := by
  obtain ⟨b, hb, hmem, h⟩ := hE.exists_connecting_eq_mk c
  rw [h, mk_connecting_eq_one_iff]
  constructor
  · -- If `b * i a` is fixed, it is a fixed point of `A` lifting `c`.
    rintro ⟨a, ha⟩
    exact ⟨b * i a, ha, by simp [hb, hE.mulExact.apply_apply_eq_one]⟩
  · -- A fixed lift `a` differs from `b` by an element of `A'`.
    rintro ⟨a, ha, hac⟩
    obtain ⟨x, hx⟩ := (hE.mulExact (b⁻¹ * a)).mp (by simp [hac, hb])
    exact ⟨x, by rwa [hx, mul_inv_cancel_left]⟩

omit [ContinuousSMul G A] in
/-- **Lifting fixed points**: if `H¹(G, A')` is trivial and `b : A` lies above a fixed point of
`A''`, then some fixed point of `A` lies above the same point. The action on `A` need not be
continuous: only the orbit map of `b` has to be. -/
theorem exists_mem_fixedPoints_apply_eq [Subsingleton (NonabelianH1 G A')] {b : A}
    (hb : p b ∈ FixedPoints.subgroup G A'') (hcont : Continuous fun g : G ↦ g • b) :
    ∃ a ∈ FixedPoints.subgroup G A, p a = p b := by
  let c : Cocycle G A := ⟨fun g ↦ b⁻¹ * g • b, hcont.const_mul _, fun g g' ↦ by
    simp only [smul_mul', smul_inv', mul_smul]
    group⟩
  have hmem (g : G) : c g ∈ Set.range i :=
    (hE.mulExact _).mp <| by simp [c, hE.map_smul_right, hb g]
  obtain ⟨a, ha⟩ := (mk_eq_one_iff_exists_mul_mem_fixedPoints hE.compatible_left
    hE.isEmbedding.injective (c.apply_liftOfMemRange i hE.isEmbedding hE.compatible_left hmem)).mp
    (Subsingleton.elim _ _)
  exact ⟨b * i a, ha, by simp [hE.mulExact.apply_apply_eq_one]⟩

/-- **The fibres of the connecting map** are the orbits of `Aᴳ`, acting on `A''ᴳ` by left
multiplication through `p`. -/
theorem connecting_eq_connecting_iff {c c' : FixedPoints.subgroup G A''} :
    hE.connecting c = hE.connecting c' ↔ ∃ a ∈ FixedPoints.subgroup G A, p a * c' = c := by
  have key : hE.connecting (c * c'⁻¹) = hE.smul c' (hE.connecting c) := by
    rw [connecting_eq_smul, connecting_eq_smul, ← hE.mul_smul, mul_inv_rev, inv_inv]
  have hc' : hE.smul c' (hE.connecting c') = 1 := by
    rw [connecting_eq_smul, hE.smul_inv_smul]
  -- Acting by `c'` is injective, so `δ c = δ c'` exactly when `δ (c * c'⁻¹) = 1`.
  have hinj : hE.connecting c = hE.connecting c' ↔ hE.connecting (c * c'⁻¹) = 1 := by
    rw [key, ← hc']
    refine ⟨congrArg _, fun h ↦ ?_⟩
    simpa only [hE.inv_smul_smul] using congrArg (hE.smul c'⁻¹) h
  simp only [hinj, hE.connecting_eq_one_iff, Subgroup.coe_mul, Subgroup.coe_inv,
    eq_mul_inv_iff_mul_eq]

/-- **The fibres of `H¹(G, A') → H¹(G, A)` are the `A''ᴳ`-orbits**: two classes have the same image
in `H¹(G, A)` exactly when one is carried to the other by a fixed point of `A''`. -/
theorem map_eq_map_iff {x y : NonabelianH1 G A'} :
    map (ContinuousMonoidHom.id G) i hE.compatible_left x =
        map (ContinuousMonoidHom.id G) i hE.compatible_left y ↔
      ∃ c : FixedPoints.subgroup G A'', hE.smul c x = y := by
  induction x using induction_on with | mk f =>
  induction y using induction_on with | mk f' =>
  constructor
  · rintro h
    rw [map_mk, map_mk] at h
    obtain ⟨a, ha⟩ := mk_eq_mk_iff.mp h
    simp only [Cocycle.map_apply, ContinuousMonoidHom.id_toFun] at ha
    have hfix : p a⁻¹ ∈ FixedPoints.subgroup G A'' := by
      simpa using apply_mem_fixedPoints_of_twist (p := p.toMonoidHom) (c := f) (d := f')
        hE.map_smul_right hE.mulExact.apply_apply_eq_one ha
    exact ⟨⟨p a⁻¹, hfix⟩, hE.smul_mk_eq rfl fun g ↦ by simp [ha]⟩
  · rintro ⟨c, hc⟩
    obtain ⟨b, hb⟩ := hE.surjective c
    obtain ⟨f'', hf''⟩ : ∃ f'' : Cocycle G A',
        hE.smul c (NonabelianH1.mk f) = NonabelianH1.mk f'' ∧
          ∀ g, i (f'' g) = b * i (f g) * (g • b)⁻¹ :=
      ⟨hE.smulCocycle b (hb ▸ c.property) f, hE.smul_mk hb f, hE.apply_smulCocycle _ _ f⟩
    rw [← hc, hf''.1, map_mk, map_mk]
    exact mk_eq_mk_iff.mpr ⟨b⁻¹, fun g ↦ by simp [hf''.2]⟩

/-- **Exactness at `H¹(G, A')`**: a class maps to the base point of `H¹(G, A)` exactly when it is
in the image of the connecting map. -/
theorem map_eq_one_iff_mem_range_connecting {x : NonabelianH1 G A'} :
    map (ContinuousMonoidHom.id G) i hE.compatible_left x = 1 ↔ x ∈ Set.range hE.connecting := by
  rw [← map_one (ContinuousMonoidHom.id G) i hE.compatible_left, hE.map_eq_map_iff]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, by rw [connecting_eq_smul, ← hc, hE.inv_smul_smul]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, by rw [connecting_eq_smul, hE.smul_inv_smul]⟩

/-- **Exactness at `H¹(G, A)`**: a class maps to the base point of `H¹(G, A'')` exactly when it
comes from `H¹(G, A')`. -/
theorem map_eq_one_iff_mem_range_map {x : NonabelianH1 G A} :
    map (ContinuousMonoidHom.id G) p hE.compatible_right x = 1 ↔
      x ∈ Set.range (map (ContinuousMonoidHom.id G) i hE.compatible_left) := by
  constructor
  · induction x using induction_on with | mk f =>
    rw [map_mk, mk_eq_one_iff]
    -- If `p (f g) = a⁻¹ * g • a`, twisting `f` by the inverse of a lift `b` of `a` lands in `A'`.
    rintro ⟨a, ha⟩
    obtain ⟨b, rfl⟩ := hE.surjective a
    have hmem : ∀ g, f.twist b⁻¹ g ∈ Set.range i := fun g ↦ (hE.mulExact _).mp <| by
      have hpf : p (f g) = (p b)⁻¹ * g • p b := by
        simpa only [Cocycle.map_apply, ContinuousMonoidHom.id_toFun] using ha g
      simp only [Cocycle.twist_apply, inv_inv, _root_.map_mul, _root_.map_inv, hpf,
        hE.map_smul_right, smul_inv']
      group
    refine ⟨NonabelianH1.mk ((f.twist b⁻¹).liftOfMemRange i hE.isEmbedding hE.compatible_left
      hmem), ?_⟩
    rw [map_mk, Cocycle.map_liftOfMemRange, mk_twist]
  · rintro ⟨y, rfl⟩
    induction y using induction_on with | mk f' =>
    rw [map_mk, map_mk, mk_eq_one_iff]
    exact ⟨1, fun g ↦ by simp [hE.mulExact.apply_apply_eq_one]⟩

/-- **Vanishing in an extension**: if `H¹(G, A')` and `H¹(G, A'')` are trivial, then `H¹(G, A)` is
trivial. No splitting of the extension is needed. -/
theorem subsingleton_nonabelianH1 [Subsingleton (NonabelianH1 G A')]
    [Subsingleton (NonabelianH1 G A'')] : Subsingleton (NonabelianH1 G A) := by
  refine subsingleton_of_forall_eq 1 fun x ↦ ?_
  obtain ⟨y, hy⟩ := (hE.map_eq_one_iff_mem_range_map (x := x)).mp (Subsingleton.elim _ _)
  rw [← hy, Subsingleton.elim y 1, NonabelianH1.map_one]

/-- **The neutral fibre of `H¹(G, A) → H¹(G, A'')`** is the quotient of `H¹(G, A')` by the action of
`A''ᴳ`: the map `H¹(G, A') → H¹(G, A)` induces a bijection from the `A''ᴳ`-orbits onto the classes
of `H¹(G, A)` mapping to the base point of `H¹(G, A'')`. -/
noncomputable def orbitRelQuotientEquiv :
    letI := hE.mulAction
    MulAction.orbitRel.Quotient (FixedPoints.subgroup G A'') (NonabelianH1 G A') ≃
      {x : NonabelianH1 G A // map (ContinuousMonoidHom.id G) p hE.compatible_right x = 1} :=
  letI := hE.mulAction
  Equiv.ofBijective
    (Quotient.lift
      (fun x ↦ ⟨map (ContinuousMonoidHom.id G) i hE.compatible_left x,
        hE.map_eq_one_iff_mem_range_map.mpr ⟨x, rfl⟩⟩)
      fun _ _ ⟨c, hc⟩ ↦ Subtype.ext (hE.map_eq_map_iff.mpr ⟨c, hc⟩).symm)
    ⟨fun x y h ↦ by
      induction x using Quotient.inductionOn
      induction y using Quotient.inductionOn
      obtain ⟨c, hc⟩ := hE.map_eq_map_iff.mp (congrArg Subtype.val h)
      exact Quotient.sound ⟨c⁻¹, by
        rw [← hc]
        exact hE.inv_smul_smul c _⟩,
    fun ⟨x, hx⟩ ↦ by
      obtain ⟨y, rfl⟩ := hE.map_eq_one_iff_mem_range_map.mp hx
      exact ⟨Quotient.mk _ y, rfl⟩⟩

/-- The orbit of a class goes to its image in `H¹(G, A)`. -/
@[simp]
theorem coe_orbitRelQuotientEquiv_mk (x : NonabelianH1 G A') :
    (hE.orbitRelQuotientEquiv (Quotient.mk _ x) : NonabelianH1 G A) =
      map (ContinuousMonoidHom.id G) i hE.compatible_left x :=
  (rfl)

variable [TopologicalSpace G'] [ContinuousMul B] [ContinuousSMul G' B]

/-- **The connecting map is natural in a morphism of extensions**: let `ψ : G' →ₜ* G` be a
continuous homomorphism, let `1 → B' → B → B'' → 1` be an extension of `G'`-groups, and let
`φ' : A' →ₜ* B'`, `φ : A →ₜ* B` and `φ'' : A'' →ₜ* B''` be continuous homomorphisms with
`j ∘ φ' = φ ∘ i` and `q ∘ φ = φ'' ∘ p`, where `φ` is compatible with `ψ`. If `c ∈ A''ᴳ` and
`c' ∈ B''ᴳ'` satisfy `φ'' c = c'`, then the map `H¹(G, A') → H¹(G', B')` induced by `(ψ, φ')`
sends `δ c` to `δ c'`. -/
theorem map_connecting (hE' : IsGroupExtension G' j q) (ψ : G' →ₜ* G) {φ' : A' →ₜ* B'}
    {φ : A →ₜ* B} {φ'' : A'' →ₜ* B''} (hφ : ∀ (g : G') (a : A), φ (ψ g • a) = g • φ a)
    (hi : j.comp φ' = φ.comp i) (hp : q.comp φ = φ''.comp p) {c : FixedPoints.subgroup G A''}
    {c' : FixedPoints.subgroup G' B''} (hc : φ'' c = c') :
    map ψ φ' (hE.compatible_left_of_comp hE' hφ hi) (hE.connecting c) = hE'.connecting c' := by
  obtain ⟨b, hb, hmem, h⟩ := hE.exists_connecting_eq_mk c
  rw [h, map_mk]
  refine (hE'.connecting_eq_mk (b := φ b) ?_ fun g ↦ ?_).symm
  · simpa [hb, hc] using DFunLike.congr_fun hp b
  · have hj :=
      DFunLike.congr_fun hi (Cocycle.connecting hE.compatible_left hE.isEmbedding b hmem (ψ g))
    simp only [ContinuousMonoidHom.comp_toFun] at hj
    simp [hj, hφ]

/-- **A local-global principle for `H¹(G, A)`**: let `ψ_v : G_v →ₜ* G` be a family of continuous
homomorphisms, let `1 → B'_v → B_v → B''_v → 1` be extensions of `G_v`-groups, and let
`φ'_v : A' →ₜ* B'_v`, `φ_v : A →ₜ* B_v` and `φ''_v : A'' →ₜ* B''_v` be continuous homomorphisms
with `j_v ∘ φ'_v = φ_v ∘ i` and `q_v ∘ φ_v = φ''_v ∘ p`, where `φ_v` is compatible with `ψ_v`.
Let `R` be a set of indices. Suppose that

* a class of `H¹(G, A'')` that is trivial in every `H¹(G_v, B''_v)` is trivial,
* the map `H¹(G, A') → ∏_{v ∈ R} H¹(G_v, B'_v)` is injective, and
* for each family `c_v ∈ B''_v^{G_v}`, some `c ∈ A''ᴳ` has `φ''_v c` in the coset
  `q_v(B_v^{G_v}) c_v` for each `v ∈ R`.

Then a class of `H¹(G, A)` that is trivial in every `H¹(G_v, B_v)` is trivial. -/
theorem eq_one_of_forall_map_eq_one {ι : Type*} {Gv Bv' Bv Bv'' : ι → Type*}
    [∀ v, Group (Gv v)] [∀ v, TopologicalSpace (Gv v)]
    [∀ v, Group (Bv' v)] [∀ v, TopologicalSpace (Bv' v)] [∀ v, MulDistribMulAction (Gv v) (Bv' v)]
    [∀ v, Group (Bv v)] [∀ v, TopologicalSpace (Bv v)] [∀ v, MulDistribMulAction (Gv v) (Bv v)]
    [∀ v, ContinuousMul (Bv v)] [∀ v, ContinuousSMul (Gv v) (Bv v)] [∀ v, Group (Bv'' v)]
    [∀ v, TopologicalSpace (Bv'' v)] [∀ v, MulDistribMulAction (Gv v) (Bv'' v)]
    {j : ∀ v, Bv' v →ₜ* Bv v} {q : ∀ v, Bv v →ₜ* Bv'' v}
    (hEv : ∀ v, IsGroupExtension (Gv v) (j v) (q v)) (ψ : ∀ v, Gv v →ₜ* G)
    {φ' : ∀ v, A' →ₜ* Bv' v} {φ : ∀ v, A →ₜ* Bv v} {φ'' : ∀ v, A'' →ₜ* Bv'' v}
    (hφ : ∀ v (g : Gv v) (a : A), φ v (ψ v g • a) = g • φ v a)
    (hi : ∀ v, (j v).comp (φ' v) = (φ v).comp i) (hp : ∀ v, (q v).comp (φ v) = (φ'' v).comp p)
    (R : Set ι)
    (hA'' : ∀ z : NonabelianH1 G A'',
      (∀ v, map (ψ v) (φ'' v) (hE.compatible_right_of_comp (hEv v) (hφ v) (hp v)) z = 1) → z = 1)
    (hA' : Function.Injective fun (y : NonabelianH1 G A') (v : R) ↦
      map (ψ v) (φ' v) (hE.compatible_left_of_comp (hEv v) (hφ v) (hi v)) y)
    (hfix : ∀ c : (v : ι) → FixedPoints.subgroup (Gv v) (Bv'' v),
      ∃ c₀ : FixedPoints.subgroup G A'',
        ∀ v ∈ R, ∃ b ∈ FixedPoints.subgroup (Gv v) (Bv v), q v b * φ'' v c₀ = c v)
    {x : NonabelianH1 G A} (hx : ∀ v, map (ψ v) (φ v) (hφ v) x = 1) : x = 1 := by
  have hψ (v : ι) : (ContinuousMonoidHom.id G).comp (ψ v) = (ψ v).comp (ContinuousMonoidHom.id _) :=
    ContinuousMonoidHom.ext fun _ ↦ rfl
  obtain ⟨y, rfl⟩ := hE.map_eq_one_iff_mem_range_map.mp <|
    hA'' (map (ContinuousMonoidHom.id G) p hE.compatible_right x) fun v ↦ by
      rw [← map_one (ContinuousMonoidHom.id (Gv v)) (q v) (hEv v).compatible_right, ← hx v]
      simp only [map_map, hψ, hp]
  have hloc (v : ι) : ∃ c : FixedPoints.subgroup (Gv v) (Bv'' v), (hEv v).connecting c =
      map (ψ v) (φ' v) (hE.compatible_left_of_comp (hEv v) (hφ v) (hi v)) y :=
    (hEv v).map_eq_one_iff_mem_range_connecting.mp <| by
      rw [← hx v]
      simp only [map_map, hψ, hi]
  choose c hc using hloc
  obtain ⟨c₀, hc₀⟩ := hfix c
  have hy : y = hE.connecting c₀ := hA' <| funext fun ⟨v, hv⟩ ↦ by
    obtain ⟨b, hb, hbc⟩ := hc₀ v hv
    dsimp only
    rw [← hc v, hE.map_connecting (hEv v) (ψ v) (hφ v) (hi v) (hp v) (c' := ⟨φ'' v c₀, fun g ↦ by
      rw [← hE.compatible_right_of_comp (hEv v) (hφ v) (hp v), c₀.property (ψ v g)]⟩) rfl]
    exact (hEv v).connecting_eq_connecting_iff.mpr ⟨b, hb, hbc⟩
  rw [hy]
  exact hE.map_eq_one_iff_mem_range_connecting.mpr ⟨c₀, rfl⟩

end Action

end IsGroupExtension

end NonabelianH1

end TauCeti
