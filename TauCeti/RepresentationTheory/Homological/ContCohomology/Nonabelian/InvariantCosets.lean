/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.ConjAct
public import TauCeti.GroupTheory.GroupAction.Orbit.FixedPoints
public import TauCeti.GroupTheory.GroupAction.Quotient.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Basic

/-!
# The exact sequence of continuous nonabelian `H¹` for a subgroup

Let a group `G` with a topology act on topological groups `A` and `B` by automorphisms, and let
`i : A →ₜ* B` be a `G`-equivariant continuous homomorphism which is a topological embedding. The
image `i(A)` is a `G`-stable subgroup of `B`, but it need **not be normal**, so there is no quotient
group. The left coset space `B ⧸ i(A)` is still a set on which `G` acts, by `g • [b] = [g • b]`,
and this file proves that the sequence of pointed sets

`1 → Aᴳ → Bᴳ → (B ⧸ i(A))ᴳ → H¹(G, A) → H¹(G, B)`

is exact at `Bᴳ`, at `(B ⧸ i(A))ᴳ` and at `H¹(G, A)`, and describes the fibres of the connecting
map `(B ⧸ i(A))ᴳ → H¹(G, A)`. Exactness at `Aᴳ`, injectivity of `Aᴳ → Bᴳ`, is immediate from
injectivity of `i` and is not stated as a lemma. The invariant cosets and the coset map are
defined for any equivariant homomorphism `f : A →* B` of groups with an action of a monoid `G`,
with no topology; the connecting map uses `f = i`.

A coset `[b]` is fixed by `G` exactly when `b⁻¹ * g • b` lies in `i(A)` for every `g`
(`TauCeti.NonabelianH1.mk_mem_invariantCosets_iff`). Then `g ↦ b⁻¹ * g • b` lifts uniquely to a
continuous cocycle `c_b` of `A`, the **connecting cocycle**
`TauCeti.NonabelianH1.Cocycle.connecting`.
Changing `b` to `b * i a` twists `c_b` by `a`, so its class depends only on the coset `[b]`, and
this defines the connecting map. No continuous section of `B → B ⧸ i(A)` is needed: continuity of
`c_b` comes from the embedding `i`.

* At `Bᴳ`: a fixed point of `B` has the base coset exactly when it comes from a fixed point of
  `A` (`TauCeti.NonabelianH1.invariantCoset_eq_invariantCoset_one_iff`); more generally two fixed
  points of `B` have the same coset exactly when they differ by a fixed point of `A`
  (`TauCeti.NonabelianH1.invariantCoset_eq_invariantCoset_iff`).
* At `(B ⧸ i(A))ᴳ`: the connecting class of `q` is the base point exactly when the coset `q` has a
  fixed representative; more generally the fibres of the connecting map are the orbits of `Bᴳ`
  acting on the cosets by left multiplication
  (`TauCeti.NonabelianH1.connecting_eq_connecting_iff`).
* At `H¹(G, A)`: a class is killed in `H¹(G, B)` exactly when it is a connecting class.

For a normal subgroup the same sequence is the beginning of the exact sequence of
`TauCeti/RepresentationTheory/Homological/ContCohomology/Nonabelian/ExactSequence.lean`. The
non-normal case is needed for the subgroup `U(ℚ_p) ≤ U(B_cris)` of points of a unipotent group:
the image of its connecting map is the set of crystalline classes in `H¹(G, U(ℚ_p))` (Kim, 2009).
Unlike the normal case, `(B ⧸ i(A))ᴳ` carries no group structure, and only `Bᴳ` acts on it.

The same sequence classifies the `G`-fixed points of an orbit. Let `B` act on a set `X` through
`φ : B →* H`, compatibly with an action of `G` on `X`, and let `x₀` be a `G`-fixed point with
stabilizer `i(A)`. The `G`-fixed points of the orbit of `x₀`, modulo `Bᴳ`, are in bijection with
the kernel of `H¹(G, A) → H¹(G, B)`; the point `φ b • x₀` goes to the class of `g ↦ b⁻¹ * g • b`.
For the action by conjugation and a `G`-fixed element `δ` with centralizer `i(A)`, these are the
`G`-fixed conjugates of `δ` modulo conjugation by `Bᴳ`. This parametrizes the rational classes in
the geometric conjugacy class of a rational element.

## Main definitions

* `TauCeti.NonabelianH1.Cocycle.connecting`: the connecting cocycle `c_b` of an element `b` whose
  coset is invariant, with `i (c_b g) = b⁻¹ * g • b`.
* `TauCeti.NonabelianH1.invariantCosets`: the `G`-invariant left cosets `(B ⧸ f(A))ᴳ` of the
  range of an equivariant homomorphism `f`.
* `TauCeti.NonabelianH1.invariantCoset`: the coset map `Bᴳ → (B ⧸ f(A))ᴳ`.
* `TauCeti.NonabelianH1.connecting`: the connecting map `(B ⧸ i(A))ᴳ → H¹(G, A)`.
* `TauCeti.NonabelianH1.connectingEquiv`: the invariant cosets modulo `Bᴳ` are in bijection with
  the kernel of `H¹(G, A) → H¹(G, B)` (Serre I.5.4, Corollary 1).
* `TauCeti.NonabelianH1.orbitConnecting`: the connecting map from the `G`-fixed points
  of the orbit of `x₀` (`TauCeti.MulAction.orbitFixedPoints`) to `H¹(G, A)`.
* `TauCeti.NonabelianH1.orbitConnectingEquiv`: the `Bᴳ`-orbits of the fixed points of the orbit are
  in bijection with the kernel of `H¹(G, A) → H¹(G, B)`.
* `TauCeti.NonabelianH1.conjConnectingEquiv`: the `G`-fixed conjugates of `δ` modulo `Bᴳ` are in
  bijection with the kernel of `H¹(G, A) → H¹(G, B)`, for `i(A)` the centralizer of `δ`.

## Main results

* `TauCeti.NonabelianH1.mk_connecting_eq_mk_connecting_iff`: two connecting cocycles are
  cohomologous exactly when their lifts satisfy `b' = t * b * i a` with `t` fixed by `G`.
* `TauCeti.NonabelianH1.mk_connecting_eq_one_iff`: a connecting class is the base point exactly
  when the coset `b i(A)` contains a fixed point of `B`.
* `TauCeti.NonabelianH1.map_eq_one_iff_exists_connecting`: a class of `H¹(G, A)` is killed in
  `H¹(G, B)` exactly when it is the class of a connecting cocycle.
* `TauCeti.NonabelianH1.invariantCoset_eq_invariantCoset_one_iff`: exactness at `Bᴳ`.
* `TauCeti.NonabelianH1.invariantCoset_eq_invariantCoset_iff`: the fibres of the coset map
  `Bᴳ → (B ⧸ f(A))ᴳ` are the `Aᴳ`-orbits.
* `TauCeti.NonabelianH1.connecting_eq_one_iff`: exactness at `(B ⧸ i(A))ᴳ`.
* `TauCeti.NonabelianH1.connecting_eq_connecting_iff`: the fibres of the connecting map are the
  orbits of `Bᴳ`.
* `TauCeti.NonabelianH1.map_eq_one_iff_mem_range_connecting`: exactness at `H¹(G, A)`.
* `TauCeti.NonabelianH1.orbitConnecting_eq_one_iff`: exactness at the `G`-fixed points of the
  orbit.
* `TauCeti.NonabelianH1.orbitConnecting_eq_orbitConnecting_iff`: the fibres of the connecting
  map of an orbit are the orbits of `Bᴳ`.
* `TauCeti.NonabelianH1.orbitFixedPoints_eq_invariantCosets`: the invariant cosets are the
  `G`-fixed points of the orbit of `[1]`; the statements on invariant cosets are the case
  `X = B ⧸ i(A)` of the statements on orbits.
* `TauCeti.NonabelianH1.map_eq_one_iff_mem_range_orbitConnecting`: the image of
  `orbitConnecting` is the kernel of `H¹(G, A) → H¹(G, B)`.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.5.4, the exact sequence associated to a
  subgroup, and its Corollary 1: the kernel of `H¹(G, A) → H¹(G, B)` is `(B ⧸ A)ᴳ` modulo `Bᴳ`.
* J.-P. Labesse, *Cohomologie, stabilisation et changement de base*, Astérisque 257 (1999), §2.3,
  rational and stable conjugacy.
* M. Kim, *The motivic fundamental group of `P¹ ∖ {0, 1, ∞}` and the theorem of Siegel*, Invent.
  Math. 161 (2005), §1.
* M. Kim, *The unipotent Albanese map and Selmer varieties for curves*, Publ. RIMS 45 (2009),
  §2.
-/

public section

open Topology

namespace TauCeti

namespace NonabelianH1

section InvariantCosets

variable {G A B : Type*} [Monoid G] [Group A] [MulDistribMulAction G A]
  [Group B] [MulDistribMulAction G B] (f : A →* B) (hf : ∀ (g : G) (a : A), f (g • a) = g • f a)

/-- The **`G`-invariant left cosets** `(B ⧸ f(A))ᴳ` of the range of an equivariant homomorphism
`f`, for the action `g • [b] = [g • b]` of `MonoidHom.quotientAction_range`. The range need not be
normal. -/
def invariantCosets : Set (B ⧸ f.range) :=
  haveI := MonoidHom.quotientAction_range f hf
  MulAction.fixedPoints G (B ⧸ f.range)

/-- The invariant cosets are the fixed points of the action of `G` on the cosets. -/
theorem invariantCosets_def :
    haveI := MonoidHom.quotientAction_range f hf
    invariantCosets f hf = MulAction.fixedPoints G (B ⧸ f.range) :=
  (rfl)

/-- The coset `[b]` is invariant exactly when `b⁻¹ * g • b` lies in `f(A)` for every `g`. -/
theorem mk_mem_invariantCosets_iff {b : B} :
    (b : B ⧸ f.range) ∈ invariantCosets f hf ↔ ∀ g : G, b⁻¹ * g • b ∈ f.range := by
  have := MonoidHom.quotientAction_range f hf
  simp only [invariantCosets_def, MulAction.mem_fixedPoints, MulAction.Quotient.smul_mk]
  exact forall_congr' fun g ↦ by rw [eq_comm, QuotientGroup.eq]

/-- The fixed points `Bᴳ` act on the invariant cosets by left multiplication. -/
instance : MulAction (FixedPoints.subgroup G B) (invariantCosets f hf) :=
  haveI := MonoidHom.quotientAction_range f hf
  SubMulAction.mulAction
    { carrier := invariantCosets f hf
      smul_mem' := fun t q hq ↦ by
        rw [invariantCosets_def, MulAction.mem_fixedPoints] at hq ⊢
        intro g
        rw [Subgroup.smul_def, smul_distrib_smul,
          (FixedPoints.mem_subgroup G B _).mp t.property g, hq g] }

/-- The action of `t` in `Bᴳ` on an invariant coset is left multiplication by `t`. -/
@[simp]
theorem coe_smul_invariantCosets (t : FixedPoints.subgroup G B) (q : invariantCosets f hf) :
    ((t • q : invariantCosets f hf) : B ⧸ f.range) = (t : B) • (q : B ⧸ f.range) :=
  (rfl)

/-- The **coset map** `Bᴳ → (B ⧸ f(A))ᴳ`, sending a fixed point of `B` to its left coset. -/
def invariantCoset (b : FixedPoints.subgroup G B) : invariantCosets f hf :=
  ⟨(b : B), (mk_mem_invariantCosets_iff f hf).mpr fun g ↦ by
    rw [(FixedPoints.mem_subgroup G B _).mp b.property g, inv_mul_cancel]
    exact one_mem _⟩

/-- The coset map sends a fixed point `b` to its coset `[b]`. -/
@[simp]
theorem coe_invariantCoset (b : FixedPoints.subgroup G B) :
    (invariantCoset f hf b : B ⧸ f.range) = ((b : B) : B ⧸ f.range) :=
  (rfl)

/-- The coset map is equivariant for left multiplication by `Bᴳ`. -/
@[simp]
theorem smul_invariantCoset (t b : FixedPoints.subgroup G B) :
    t • invariantCoset f hf b = invariantCoset f hf (t * b) :=
  Subtype.ext <| by
    rw [coe_smul_invariantCosets, coe_invariantCoset, coe_invariantCoset,
      MulAction.Quotient.smul_mk, smul_eq_mul, Subgroup.coe_mul]

/-- **The fibres of the coset map `Bᴳ → (B ⧸ f(A))ᴳ`** are the orbits of `Aᴳ` acting by right
multiplication through `f`. -/
theorem invariantCoset_eq_invariantCoset_iff (hinj : Function.Injective f)
    {b b' : FixedPoints.subgroup G B} :
    invariantCoset f hf b = invariantCoset f hf b' ↔
      ∃ a ∈ FixedPoints.subgroup G A, (b : B) * f a = b' := by
  have hb := (FixedPoints.mem_subgroup G B _).mp b.property
  have hb' := (FixedPoints.mem_subgroup G B _).mp b'.property
  rw [Subtype.ext_iff, coe_invariantCoset, coe_invariantCoset, QuotientGroup.eq,
    MonoidHom.mem_range]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨a, (FixedPoints.mem_subgroup G A a).mpr fun g ↦ hinj ?_,
      by rw [ha, mul_inv_cancel_left]⟩,
    fun ⟨a, _, ha⟩ ↦ ⟨a, by rw [← ha, inv_mul_cancel_left]⟩⟩
  rw [hf, ha, smul_mul', smul_inv', hb, hb']

/-- **Exactness at `Bᴳ`**: a fixed point of `B` has the base coset `[1]` exactly when it comes from
a fixed point of `A`. -/
theorem invariantCoset_eq_invariantCoset_one_iff (hinj : Function.Injective f)
    {b : FixedPoints.subgroup G B} :
    invariantCoset f hf b = invariantCoset f hf 1 ↔ ∃ a ∈ FixedPoints.subgroup G A, f a = b := by
  rw [eq_comm, invariantCoset_eq_invariantCoset_iff f hf hinj]
  simp

/-- **The invariant cosets are the `G`-fixed points of the orbit** of the base coset `[1]` under
left multiplication. -/
theorem orbitFixedPoints_eq_invariantCosets :
    haveI := MonoidHom.quotientAction_range f hf
    MulAction.orbitFixedPoints G (MonoidHom.id B) ((1 : B) : B ⧸ f.range) = invariantCosets f hf :=
  haveI := MonoidHom.quotientAction_range f hf
  Set.ext fun q ↦ by
    rw [invariantCosets_def]
    exact MulAction.mem_orbitFixedPoints_iff.trans <| and_iff_left
      ⟨q.out, by simp⟩

end InvariantCosets

section Stabilizer

variable {A B : Type*} [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]

/-- The stabilizer of the base coset `[1]` of `B ⧸ i(A)` is `i(A)`. -/
private theorem id_smul_mk_one_eq_self_iff_mem_range (i : A →ₜ* B) (b : B) :
    MonoidHom.id B b • ((1 : B) : B ⧸ (i : A →* B).range) = ((1 : B) : B ⧸ (i : A →* B).range) ↔
      b ∈ Set.range i := by
  rw [MonoidHom.id_apply, ← MulAction.mem_stabilizer_iff, MulAction.stabilizer_quotient,
    MonoidHom.mem_range, Set.mem_range, MonoidHom.coe_ofClass]

/-- If `i(A)` is the centralizer of `δ`, it is the stabilizer of `δ` under conjugation. -/
private theorem toConjAct_smul_eq_self_iff_mem_range {i : A →ₜ* B} {δ : B}
    (hC : Set.range i = Subgroup.centralizer {δ}) (b : B) :
    ((ConjAct.toConjAct : B ≃* ConjAct B) : B →* ConjAct B) b • δ = δ ↔ b ∈ Set.range i := by
  rw [MonoidHom.coe_ofClass, ConjAct.toConjAct_smul_eq_self_iff, hC, SetLike.mem_coe,
    Subgroup.mem_centralizer_singleton_iff]

end Stabilizer

variable {G A B : Type*} [Group G] [TopologicalSpace G]
  [Group A] [TopologicalSpace A] [MulDistribMulAction G A]
  [Group B] [TopologicalSpace B] [MulDistribMulAction G B]
  {i : A →ₜ* B} (h : ∀ (g : G) (a : A), i (ContinuousMonoidHom.id G g • a) = g • i a)

include h in
/-- The equivariance of `i`, from the compatibility `h` of the pair `(ContinuousMonoidHom.id G, i)`
taken by `TauCeti.NonabelianH1.map`. -/
protected theorem map_smul (g : G) (a : A) : i (g • a) = g • i a := by
  simpa using h g a

variable [ContinuousMul B] [ContinuousSMul G B]

namespace Cocycle

variable (hi : IsEmbedding i)

/-- The **connecting cocycle** `c_b` of `b : B` whose left coset `b i(A)` is `G`-invariant: the
unique continuous cocycle of `A` with `i (c_b g) = b⁻¹ * g • b`
(`TauCeti.NonabelianH1.Cocycle.eq_connecting_iff`). -/
noncomputable def connecting (b : B) (hb : ∀ g : G, b⁻¹ * g • b ∈ Set.range i) : Cocycle G A :=
  ((1 : Cocycle G B).twist b).liftOfMemRange i hi h fun g ↦ by simpa using hb g

variable {b : B} (hb : ∀ g : G, b⁻¹ * g • b ∈ Set.range i)

/-- The defining property of the connecting cocycle: `i (c_b g) = b⁻¹ * g • b`. -/
@[simp]
theorem apply_connecting (g : G) : i (connecting h hi b hb g) = b⁻¹ * g • b := by
  simp [connecting]

/-- A cocycle of `A` is the connecting cocycle of `b` exactly when `i ∘ c` is `g ↦ b⁻¹ * g • b`. -/
theorem eq_connecting_iff {c : Cocycle G A} :
    c = connecting h hi b hb ↔ ∀ g, i (c g) = b⁻¹ * g • b := by
  refine ⟨?_, fun hc ↦ ext fun g ↦ hi.injective ?_⟩
  · rintro rfl
    exact apply_connecting h hi hb
  · rw [hc, apply_connecting]

/-- The connecting cocycle of a fixed point of `B` is trivial. -/
theorem connecting_eq_one (hfix : b ∈ FixedPoints.subgroup G B) : connecting h hi b hb = 1 := by
  have hfix' := (FixedPoints.mem_subgroup G B b).mp hfix
  exact ((eq_connecting_iff h hi hb).mpr fun g ↦ by simp [hfix']).symm

/-- The image in `B` of the connecting cocycle of `b` is the twist of the trivial cocycle by `b`,
the coboundary `g ↦ b⁻¹ * g • b`. -/
@[simp]
theorem map_connecting :
    (connecting h hi b hb).map (ContinuousMonoidHom.id G) i h = (1 : Cocycle G B).twist b :=
  map_liftOfMemRange i hi h _ _

/-- **Change of lift**: replacing `b` by `b * i a` twists the connecting cocycle by `a`. -/
theorem connecting_mul_apply (a : A) (hba : ∀ g : G, (b * i a)⁻¹ * g • (b * i a) ∈ Set.range i)
    (g : G) : connecting h hi (b * i a) hba g = a⁻¹ * connecting h hi b hb g * g • a :=
  hi.injective <| by simp [NonabelianH1.map_smul h, smul_mul', mul_assoc]

end Cocycle

variable (hi : IsEmbedding i) {b : B} (hb : ∀ g : G, b⁻¹ * g • b ∈ Set.range i)

/-- The class of the connecting cocycle depends only on the coset `b i(A)`. -/
theorem mk_connecting_mul (a : A) (hba : ∀ g : G, (b * i a)⁻¹ * g • (b * i a) ∈ Set.range i) :
    mk (Cocycle.connecting h hi (b * i a) hba) = mk (Cocycle.connecting h hi b hb) :=
  (mk_eq_mk_iff.mpr ⟨a, Cocycle.connecting_mul_apply h hi hb a hba⟩).symm

/-- A connecting class is killed in `H¹(G, B)`: its image is the class of the coboundary
`g ↦ b⁻¹ * g • b`. -/
theorem map_mk_connecting :
    map (ContinuousMonoidHom.id G) i h (mk (Cocycle.connecting h hi b hb)) = 1 := by
  simp

/-- **Fibres of the connecting class**: the connecting classes of `b` and `b'` agree exactly when
`b' = t * b * i a` for a fixed point `t` of `B` and some `a : A`. -/
theorem mk_connecting_eq_mk_connecting_iff {b' : B}
    (hb' : ∀ g : G, b'⁻¹ * g • b' ∈ Set.range i) :
    mk (Cocycle.connecting h hi b hb) = mk (Cocycle.connecting h hi b' hb') ↔
      ∃ t ∈ FixedPoints.subgroup G B, ∃ a : A, b' = t * b * i a := by
  rw [mk_eq_mk_iff]
  constructor
  · -- From `b'⁻¹ * g • b' = (i a)⁻¹ * b⁻¹ * g • b * g • i a`, `t = b' * (i a)⁻¹ * b⁻¹` is fixed.
    rintro ⟨a, ha⟩
    refine ⟨b' * (i a)⁻¹ * b⁻¹, (FixedPoints.mem_subgroup G B _).mpr fun g ↦ ?_, a, by group⟩
    have hg := congrArg i (ha g)
    simp only [Cocycle.apply_connecting, map_mul, map_inv, NonabelianH1.map_smul h] at hg
    have hgb' : g • b' = b' * ((i a)⁻¹ * (b⁻¹ * g • b) * g • i a) := by
      rw [← hg]
      group
    simp only [smul_mul', smul_inv', hgb']
    group
  · rintro ⟨t, ht, a, rfl⟩
    have ht' := (FixedPoints.mem_subgroup G B t).mp ht
    refine ⟨a, fun g ↦ hi.injective ?_⟩
    simp only [Cocycle.apply_connecting, map_mul, map_inv, NonabelianH1.map_smul h, smul_mul', ht']
    group

/-- **Trivial connecting classes**: the connecting class of `b` is the base point exactly when the
coset `b i(A)` contains a fixed point of `B`. -/
theorem mk_connecting_eq_one_iff :
    mk (Cocycle.connecting h hi b hb) = 1 ↔ ∃ a : A, b * i a ∈ FixedPoints.subgroup G B := by
  -- The base point is the connecting class of `1`, so this is the fibre of the class of `1`.
  have h1 : ∀ g : G, (1 : B)⁻¹ * g • (1 : B) ∈ Set.range i := fun g ↦ ⟨1, by simp⟩
  rw [← mk_one, ← Cocycle.connecting_eq_one h hi h1 (one_mem _), eq_comm,
    mk_connecting_eq_mk_connecting_iff]
  refine ⟨fun ⟨t, ht, a, hb⟩ ↦ ⟨a⁻¹, by simpa [hb, mul_assoc] using ht⟩,
    fun ⟨a, ha⟩ ↦ ⟨_, ha, a⁻¹, by simp [mul_assoc]⟩⟩

/-- **The kernel of `H¹(G, A) → H¹(G, B)`**: a class is killed in `H¹(G, B)` exactly when it is the
class of a connecting cocycle. -/
theorem map_eq_one_iff_exists_connecting {x : NonabelianH1 G A} :
    map (ContinuousMonoidHom.id G) i h x = 1 ↔
      ∃ (b : B) (hb : ∀ g : G, b⁻¹ * g • b ∈ Set.range i),
        mk (Cocycle.connecting h hi b hb) = x := by
  refine ⟨fun hx ↦ ?_, fun ⟨b, hb, hx⟩ ↦ hx ▸ map_mk_connecting h hi hb⟩
  induction x using induction_on with | mk c =>
  rw [map_mk, mk_eq_one_iff] at hx
  obtain ⟨b, hc⟩ := hx
  simp only [Cocycle.map_apply, ContinuousMonoidHom.id_toFun] at hc
  exact ⟨b, fun g ↦ ⟨c g, hc g⟩, congrArg mk ((Cocycle.eq_connecting_iff h hi _).mpr hc).symm⟩

/-- The connecting cocycles of two representatives of the same coset have the same class. -/
private theorem mk_connecting_eq_of_mk_eq {b' : B}
    (hb' : ∀ g : G, b'⁻¹ * g • b' ∈ Set.range i)
    (hbb' : (b : B ⧸ (i : A →* B).range) = b') :
    mk (Cocycle.connecting h hi b hb) = mk (Cocycle.connecting h hi b' hb') := by
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp (QuotientGroup.eq.mp hbb')
  rw [MonoidHom.coe_ofClass] at ha
  obtain rfl : b' = b * i a := by rw [ha, mul_inv_cancel_left]
  exact (mk_connecting_mul h hi hb a hb').symm

open _root_.MulAction _root_.TauCeti.MulAction

section Orbit

variable {H X : Type*} [Monoid H] [MulAction H X] [MulAction G X] {φ : B →* H} {x₀ : X}
  (hφ : ∀ (g : G) (b : B) (x : X), g • (φ b • x) = φ (g • b) • (g • x))
  (hx₀ : x₀ ∈ fixedPoints G X) (hstab : ∀ b : B, φ b • x₀ = x₀ ↔ b ∈ Set.range i)

/-- The **connecting class** of a `G`-fixed point `x = φ b • x₀` of the orbit of `x₀`: the class
of the connecting cocycle `c_b` of `A`, with `i (c_b g) = b⁻¹ * g • b`
(`TauCeti.NonabelianH1.orbitConnecting_eq_mk`). -/
noncomputable def orbitConnecting (x : orbitFixedPoints G φ x₀) : NonabelianH1 G A :=
  mk (Cocycle.connecting h hi (mem_orbitFixedPoints_iff.mp x.property).right.choose
    (inv_mul_smul_mem_of_smul_eq hstab hφ hx₀
      (mem_orbitFixedPoints_iff.mp x.property).right.choose_spec))

/-- The connecting class of a fixed point `x = φ b • x₀` is the class of the connecting cocycle
of `b`, for every `b` with `φ b • x₀ = x`. -/
theorem orbitConnecting_eq_mk {x : orbitFixedPoints G φ x₀} {b : B} (hbx : φ b • x₀ = x) :
    orbitConnecting h hi hφ hx₀ hstab x =
      mk (Cocycle.connecting h hi b (inv_mul_smul_mem_of_smul_eq hstab hφ hx₀ hbx)) :=
  mk_connecting_eq_of_mk_eq h hi _ _ (QuotientGroup.eq.mpr (MonoidHom.mem_range.mpr
    ((smul_eq_smul_iff_inv_mul_mem hstab).mp
      ((mem_orbitFixedPoints_iff.mp x.property).right.choose_spec.trans hbx.symm))))

/-- The connecting class of the base point `x₀` is the base point of `H¹(G, A)`. -/
@[simp]
theorem orbitConnecting_mk_self :
    orbitConnecting h hi hφ hx₀ hstab ⟨x₀, mem_orbitFixedPoints_self hx₀⟩ = 1 := by
  rw [orbitConnecting_eq_mk h hi hφ hx₀ hstab (x := ⟨x₀, mem_orbitFixedPoints_self hx₀⟩)
      (b := 1) (by simp), Cocycle.connecting_eq_one h hi _ (one_mem _), mk_one]

/-- **The fibres of the connecting map of the orbit** are the orbits of `Bᴳ`: two fixed points
of the orbit have the same connecting class exactly when `φ t` maps one to the other for some
`t ∈ Bᴳ`. -/
theorem orbitConnecting_eq_orbitConnecting_iff {x y : orbitFixedPoints G φ x₀} :
    orbitConnecting h hi hφ hx₀ hstab x = orbitConnecting h hi hφ hx₀ hstab y ↔
      ∃ t ∈ FixedPoints.subgroup G B, φ t • (x : X) = y := by
  obtain ⟨-, b, hb⟩ := mem_orbitFixedPoints_iff.mp x.property
  obtain ⟨-, b', hb'⟩ := mem_orbitFixedPoints_iff.mp y.property
  rw [orbitConnecting_eq_mk h hi hφ hx₀ hstab hb, orbitConnecting_eq_mk h hi hφ hx₀ hstab hb',
    mk_connecting_eq_mk_connecting_iff, ← hb, ← hb']
  refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
  rw [← mul_smul, ← _root_.map_mul, smul_eq_smul_iff_inv_mul_mem hstab, Set.mem_range]
  exact exists_congr fun a ↦ by rw [eq_inv_mul_iff_mul_eq, eq_comm]

/-- **Exactness at the fixed points of the orbit**: the connecting class of `x` is the base point
exactly when `x = φ t • x₀` for a fixed point `t` of `B`. -/
theorem orbitConnecting_eq_one_iff {x : orbitFixedPoints G φ x₀} :
    orbitConnecting h hi hφ hx₀ hstab x = 1 ↔ ∃ t ∈ FixedPoints.subgroup G B, φ t • x₀ = x := by
  rw [← orbitConnecting_mk_self h hi hφ hx₀ hstab, eq_comm, orbitConnecting_eq_orbitConnecting_iff]

/-- **The kernel of `H¹(G, A) → H¹(G, B)`** is the image of the connecting map of the orbit. -/
theorem map_eq_one_iff_mem_range_orbitConnecting {y : NonabelianH1 G A} :
    map (ContinuousMonoidHom.id G) i h y = 1 ↔
      y ∈ Set.range (orbitConnecting h hi hφ hx₀ hstab) := by
  rw [map_eq_one_iff_exists_connecting h hi]
  refine ⟨fun ⟨b, hb, hy⟩ ↦ ?_, ?_⟩
  · exact ⟨⟨_, mem_orbitFixedPoints_iff.mpr
        ⟨(smul_mem_fixedPoints_iff_inv_mul_smul_mem hstab hφ hx₀).mpr hb, b, rfl⟩⟩,
      (orbitConnecting_eq_mk h hi hφ hx₀ hstab rfl).trans hy⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨-, b, hb⟩ := mem_orbitFixedPoints_iff.mp x.property
    exact ⟨b, _, (orbitConnecting_eq_mk h hi hφ hx₀ hstab hb).symm⟩

/-- The connecting class of a fixed point of the orbit is killed in `H¹(G, B)`. -/
@[simp]
theorem map_orbitConnecting (x : orbitFixedPoints G φ x₀) :
    map (ContinuousMonoidHom.id G) i h (orbitConnecting h hi hφ hx₀ hstab x) = 1 :=
  (map_eq_one_iff_mem_range_orbitConnecting h hi hφ hx₀ hstab).mpr ⟨x, rfl⟩

/-- The connecting class is invariant under the action of `Bᴳ`. -/
@[simp]
theorem orbitConnecting_smul (t : FixedPoints.subgroup G B) (x : orbitFixedPoints G φ x₀) :
    letI : MulAction (FixedPoints.subgroup G B) (orbitFixedPoints G φ x₀) :=
      orbitFixedPointsSubgroupMulAction hφ
    orbitConnecting h hi hφ hx₀ hstab (t • x) = orbitConnecting h hi hφ hx₀ hstab x :=
  ((orbitConnecting_eq_orbitConnecting_iff h hi hφ hx₀ hstab).mpr
    ⟨t, t.property, by simp⟩).symm

/-- **The `G`-fixed points of the orbit of a fixed point `x₀`, modulo `Bᴳ`**, are in bijection
with the kernel of `H¹(G, A) → H¹(G, B)`, for `A` embedded in `B` as the stabilizer of `x₀`. The
orbit of `x = φ b • x₀` goes to the class of the cocycle `g ↦ b⁻¹ * g • b`
(`TauCeti.NonabelianH1.orbitConnecting_eq_mk`). For a normal subgroup with quotient `C`, the next
step of the sequence is `TauCeti.NonabelianH1.IsGroupExtension.orbitRelQuotientEquiv`: `H¹(G, A)`
modulo `Cᴳ` is in bijection with the kernel of `H¹(G, B) → H¹(G, C)`. -/
noncomputable def orbitConnectingEquiv :
    letI : MulAction (FixedPoints.subgroup G B) (orbitFixedPoints G φ x₀) :=
      orbitFixedPointsSubgroupMulAction hφ
    orbitRel.Quotient (FixedPoints.subgroup G B) (orbitFixedPoints G φ x₀) ≃
      {y : NonabelianH1 G A // map (ContinuousMonoidHom.id G) i h y = 1} :=
  letI : MulAction (FixedPoints.subgroup G B) (orbitFixedPoints G φ x₀) :=
    orbitFixedPointsSubgroupMulAction hφ
  (Quotient.congrRight fun x y ↦ by
      rw [Setoid.ker_def, eq_comm, orbitConnecting_eq_orbitConnecting_iff]
      exact (orbitRel_apply.trans mem_orbit_iff).trans
        ⟨fun ⟨t, ht⟩ ↦ ⟨t, t.property, by simp [← ht]⟩,
          fun ⟨t, ht, htx⟩ ↦ ⟨⟨t, ht⟩, Subtype.ext (by simpa using htx)⟩⟩).trans
    ((Setoid.quotientKerEquivRange (orbitConnecting h hi hφ hx₀ hstab)).trans
      (Set.equivOfEq (t := {y | map (ContinuousMonoidHom.id G) i h y = 1}) (Set.ext fun _ ↦
        (map_eq_one_iff_mem_range_orbitConnecting h hi hφ hx₀ hstab).symm)))

/-- The orbit of a fixed point `x` goes to its connecting class. -/
@[simp]
theorem coe_orbitConnectingEquiv_mk (x : orbitFixedPoints G φ x₀) :
    letI : MulAction (FixedPoints.subgroup G B) (orbitFixedPoints G φ x₀) :=
      orbitFixedPointsSubgroupMulAction hφ
    (orbitConnectingEquiv h hi hφ hx₀ hstab (Quotient.mk _ x) : NonabelianH1 G A) =
      orbitConnecting h hi hφ hx₀ hstab x :=
  (rfl)

end Orbit

section Coset

/-- The **connecting map** `(B ⧸ i(A))ᴳ → H¹(G, A)`, sending an invariant coset `[b]` to the class
of the connecting cocycle `g ↦ b⁻¹ * g • b` (`TauCeti.NonabelianH1.connecting_eq_mk`). -/
noncomputable def connecting (q : invariantCosets (i : A →* B) (NonabelianH1.map_smul h)) :
    NonabelianH1 G A :=
  mk (Cocycle.connecting h hi (q : B ⧸ (i : A →* B).range).out fun g ↦ by
    simpa using (mk_mem_invariantCosets_iff _ (NonabelianH1.map_smul h)).mp
      (by rw [QuotientGroup.out_eq']; exact q.property) g)

/-- The connecting map on a representative: `δ [b]` is the class of the connecting cocycle of any
representative `b`. -/
theorem connecting_eq_mk {q : invariantCosets (i : A →* B) (NonabelianH1.map_smul h)}
    (hbq : (b : B ⧸ (i : A →* B).range) = q) :
    connecting h hi q = mk (Cocycle.connecting h hi b hb) :=
  mk_connecting_eq_of_mk_eq h hi _ hb (by rw [QuotientGroup.out_eq', hbq])

/-- The connecting map sends the coset of a fixed point of `B` to the base point. -/
@[simp]
theorem connecting_invariantCoset (t : FixedPoints.subgroup G B) :
    connecting h hi (invariantCoset (i : A →* B) (NonabelianH1.map_smul h) t) = 1 := by
  have ht := (FixedPoints.mem_subgroup G B _).mp t.property
  rw [connecting_eq_mk h hi (b := t) (fun g ↦ ⟨1, by simp [ht]⟩) rfl]
  exact (congrArg mk (Cocycle.connecting_eq_one h hi _ t.property)).trans mk_one

/-- The connecting map on an invariant coset `q` is the connecting class of `q` as a `G`-fixed
point of the orbit of `[1]`. -/
theorem connecting_eq_orbitConnecting (q : invariantCosets (i : A →* B) (NonabelianH1.map_smul h)) :
    haveI := MonoidHom.quotientAction_range (i : A →* B) (NonabelianH1.map_smul h)
    connecting h hi q = orbitConnecting h hi (φ := MonoidHom.id B) smul_distrib_smul
      QuotientGroup.mk_one_mem_fixedPoints
      (by exact id_smul_mk_one_eq_self_iff_mem_range i)
      ⟨q, (orbitFixedPoints_eq_invariantCosets (i : A →* B) (NonabelianH1.map_smul h)).ge
        q.property⟩ := by
  have := MonoidHom.quotientAction_range (i : A →* B) (NonabelianH1.map_smul h)
  rw [orbitConnecting_eq_mk h hi _ _ _ (x := ⟨(q : B ⧸ (i : A →* B).range), _⟩)
    (b := (q : B ⧸ (i : A →* B).range).out) (by simp)]
  exact connecting_eq_mk h hi _ (QuotientGroup.out_eq' _)

/-- **The fibres of the connecting map** are the orbits of `Bᴳ` acting on the invariant cosets by
left multiplication. -/
theorem connecting_eq_connecting_iff
    {q q' : invariantCosets (i : A →* B) (NonabelianH1.map_smul h)} :
    connecting h hi q = connecting h hi q' ↔
      ∃ t ∈ FixedPoints.subgroup G B,
        t • (q : B ⧸ (i : A →* B).range) = (q' : B ⧸ (i : A →* B).range) := by
  have := MonoidHom.quotientAction_range (i : A →* B) (NonabelianH1.map_smul h)
  rw [connecting_eq_orbitConnecting h hi, connecting_eq_orbitConnecting h hi,
    orbitConnecting_eq_orbitConnecting_iff]
  simp only [MonoidHom.id_apply]

/-- **Exactness at `(B ⧸ i(A))ᴳ`**: the connecting map sends an invariant coset to the base point
exactly when the coset has a representative fixed by `G`. -/
theorem connecting_eq_one_iff {q : invariantCosets (i : A →* B) (NonabelianH1.map_smul h)} :
    connecting h hi q = 1 ↔
      q ∈ Set.range (invariantCoset (i : A →* B) (NonabelianH1.map_smul h)) := by
  -- The base point is the connecting class of `[1]`, so this is the fibre of the class of `[1]`.
  rw [← connecting_invariantCoset h hi 1, eq_comm, connecting_eq_connecting_iff]
  exact ⟨fun ⟨t, ht, htq⟩ ↦ ⟨⟨t, ht⟩, Subtype.ext (by simpa using htq)⟩,
    fun ⟨t, ht⟩ ↦ ⟨t, t.property, by simp [← ht]⟩⟩

/-- The connecting map is invariant under the action of `Bᴳ`. -/
@[simp]
theorem connecting_smul (t : FixedPoints.subgroup G B)
    (q : invariantCosets (i : A →* B) (NonabelianH1.map_smul h)) :
    connecting h hi (t • q) = connecting h hi q :=
  ((connecting_eq_connecting_iff h hi).mpr
    ⟨t, t.property, (coe_smul_invariantCosets _ _ t q).symm⟩).symm

/-- **Exactness at `H¹(G, A)`**: a class is killed in `H¹(G, B)` exactly when it is in the image of
the connecting map. -/
theorem map_eq_one_iff_mem_range_connecting {x : NonabelianH1 G A} :
    map (ContinuousMonoidHom.id G) i h x = 1 ↔ x ∈ Set.range (connecting h hi) := by
  have := MonoidHom.quotientAction_range (i : A →* B) (NonabelianH1.map_smul h)
  have hfix := orbitFixedPoints_eq_invariantCosets (i : A →* B) (NonabelianH1.map_smul h)
  rw [map_eq_one_iff_mem_range_orbitConnecting h hi (φ := MonoidHom.id B)
    (x₀ := ((1 : B) : B ⧸ (i : A →* B).range)) smul_distrib_smul
    QuotientGroup.mk_one_mem_fixedPoints
    (by exact id_smul_mk_one_eq_self_iff_mem_range i)]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨⟨y, hfix.le y.property⟩,
    (connecting_eq_orbitConnecting h hi _).trans hy⟩, fun ⟨q, hq⟩ ↦
      ⟨⟨q, hfix.ge q.property⟩, (connecting_eq_orbitConnecting h hi q).symm.trans hq⟩⟩

/-- The connecting class of an invariant coset is killed in `H¹(G, B)`. -/
@[simp]
theorem map_connecting (q : invariantCosets (i : A →* B) (NonabelianH1.map_smul h)) :
    map (ContinuousMonoidHom.id G) i h (connecting h hi q) = 1 :=
  (map_eq_one_iff_mem_range_connecting h hi).mpr ⟨q, rfl⟩

/-- **Serre I.5.4, Corollary 1**: the invariant cosets `(B ⧸ i(A))ᴳ` modulo `Bᴳ` are in bijection
with the kernel of `H¹(G, A) → H¹(G, B)`. The invariant cosets are the `G`-fixed points of the
orbit of `[1]` (`TauCeti.NonabelianH1.orbitFixedPoints_eq_invariantCosets`), and an invariant
coset `q` goes to its connecting class (`TauCeti.NonabelianH1.coe_connectingEquiv_mk`). -/
noncomputable def connectingEquiv :
    orbitRel.Quotient (FixedPoints.subgroup G B)
        (invariantCosets (i : A →* B) (NonabelianH1.map_smul h)) ≃
      {y : NonabelianH1 G A // map (ContinuousMonoidHom.id G) i h y = 1} :=
  haveI := MonoidHom.quotientAction_range (i : A →* B) (NonabelianH1.map_smul h)
  letI : MulAction (FixedPoints.subgroup G B)
      (orbitFixedPoints G (MonoidHom.id B) ((1 : B) : B ⧸ (i : A →* B).range)) :=
    orbitFixedPointsSubgroupMulAction (φ := MonoidHom.id B) smul_distrib_smul
  (Quotient.congr
      (Set.equivOfEq
        (orbitFixedPoints_eq_invariantCosets (i : A →* B) (NonabelianH1.map_smul h))).symm
      fun q q' ↦ by
        simp [orbitRel_apply, mem_orbit_iff, Subtype.ext_iff]).trans
    (orbitConnectingEquiv h hi (φ := MonoidHom.id B) smul_distrib_smul
      QuotientGroup.mk_one_mem_fixedPoints
      (by exact id_smul_mk_one_eq_self_iff_mem_range i))

/-- An invariant coset `q` goes to its connecting class. -/
@[simp]
theorem coe_connectingEquiv_mk (q : invariantCosets (i : A →* B) (NonabelianH1.map_smul h)) :
    (connectingEquiv h hi (Quotient.mk _ q) : NonabelianH1 G A) = connecting h hi q := by
  have := MonoidHom.quotientAction_range (i : A →* B) (NonabelianH1.map_smul h)
  rw [connecting_eq_orbitConnecting h hi q]
  exact coe_orbitConnectingEquiv_mk h hi _ _ _ _

end Coset

section Conj

variable {δ : B} (hC : Set.range i = Subgroup.centralizer {δ}) (hδ : δ ∈ fixedPoints G B)

/-- **The `G`-fixed conjugates of a `G`-fixed element `δ`, modulo conjugation by `Bᴳ`**, are in
bijection with the kernel of `H¹(G, A) → H¹(G, B)`, for `A` embedded in `B` as the centralizer of
`δ`. The class of a fixed conjugate `b * δ * b⁻¹` goes to the class of the cocycle
`g ↦ b⁻¹ * g • b` (`TauCeti.NonabelianH1.coe_conjConnectingEquiv_mk_eq_mk`). -/
noncomputable def conjConnectingEquiv :
    letI : MulAction (FixedPoints.subgroup G B)
        (orbitFixedPoints G ((ConjAct.toConjAct : B ≃* ConjAct B) : B →* ConjAct B) δ) :=
      orbitFixedPointsSubgroupMulAction ConjAct.smul_toConjAct_smul
    orbitRel.Quotient (FixedPoints.subgroup G B)
        (orbitFixedPoints G ((ConjAct.toConjAct : B ≃* ConjAct B) : B →* ConjAct B) δ) ≃
      {y : NonabelianH1 G A // map (ContinuousMonoidHom.id G) i h y = 1} :=
  orbitConnectingEquiv h hi ConjAct.smul_toConjAct_smul hδ
    (by exact toConjAct_smul_eq_self_iff_mem_range hC)

/-- The class of a fixed conjugate `x` of `δ` goes to its connecting class. -/
@[simp]
theorem coe_conjConnectingEquiv_mk
    (x : orbitFixedPoints G ((ConjAct.toConjAct : B ≃* ConjAct B) : B →* ConjAct B) δ) :
    letI : MulAction (FixedPoints.subgroup G B)
        (orbitFixedPoints G ((ConjAct.toConjAct : B ≃* ConjAct B) : B →* ConjAct B) δ) :=
      orbitFixedPointsSubgroupMulAction ConjAct.smul_toConjAct_smul
    (conjConnectingEquiv h hi hC hδ (Quotient.mk _ x) : NonabelianH1 G A) =
      orbitConnecting h hi ConjAct.smul_toConjAct_smul hδ
        (by exact toConjAct_smul_eq_self_iff_mem_range hC) x :=
  coe_orbitConnectingEquiv_mk h hi _ hδ _ x

/-- The class of a fixed conjugate `x = b * δ * b⁻¹` of `δ` goes to the class of the connecting
cocycle `g ↦ b⁻¹ * g • b`. -/
theorem coe_conjConnectingEquiv_mk_eq_mk
    {x : orbitFixedPoints G ((ConjAct.toConjAct : B ≃* ConjAct B) : B →* ConjAct B) δ} {b : B}
    (hbx : b * δ * b⁻¹ = x) :
    letI : MulAction (FixedPoints.subgroup G B)
        (orbitFixedPoints G ((ConjAct.toConjAct : B ≃* ConjAct B) : B →* ConjAct B) δ) :=
      orbitFixedPointsSubgroupMulAction ConjAct.smul_toConjAct_smul
    (conjConnectingEquiv h hi hC hδ (Quotient.mk _ x) : NonabelianH1 G A) =
      mk (Cocycle.connecting h hi b
        (inv_mul_smul_mem_of_smul_eq (φ := ((ConjAct.toConjAct : B ≃* ConjAct B) : B →* ConjAct B))
          (by exact toConjAct_smul_eq_self_iff_mem_range hC)
          ConjAct.smul_toConjAct_smul hδ
          -- `show` states the type: the expected one has metavariables, so `rw` cannot run on it.
          (show ((ConjAct.toConjAct : B ≃* ConjAct B) : B →* ConjAct B) b • δ = x by
            rw [MonoidHom.coe_ofClass, ConjAct.toConjAct_smul]; exact hbx))) := by
  rw [coe_conjConnectingEquiv_mk]
  exact orbitConnecting_eq_mk h hi _ hδ _
    -- `show` states the type: the expected one has metavariables, so `rw` cannot run on it.
    (show ((ConjAct.toConjAct : B ≃* ConjAct B) : B →* ConjAct B) b • δ = x by
      rw [MonoidHom.coe_ofClass, ConjAct.toConjAct_smul]; exact hbx)

end Conj

end NonabelianH1

end TauCeti
