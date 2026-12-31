/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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
* At `(B ⧸ i(A))ᴳ`: the class `δ q` is the base point exactly when the coset `q` has a fixed
  representative; more generally the fibres of `δ` are the orbits of `Bᴳ` acting on the cosets by
  left multiplication (`TauCeti.NonabelianH1.connecting_eq_connecting_iff`).
* At `H¹(G, A)`: a class is killed in `H¹(G, B)` exactly when it is a connecting class.

So the connecting map induces a bijection from the `Bᴳ`-orbits of `(B ⧸ i(A))ᴳ` to the kernel of
`H¹(G, A) → H¹(G, B)` (`TauCeti.NonabelianH1.connectingEquiv`).

For a normal subgroup the same sequence is the beginning of the exact sequence of
`TauCeti/RepresentationTheory/Homological/ContCohomology/Nonabelian/ExactSequence.lean`. The
non-normal case is needed for the subgroup `U(ℚ_p) ≤ U(B_cris)` of points of a unipotent group:
the image of its connecting map is the set of crystalline classes in `H¹(G, U(ℚ_p))` (Kim, 2009).
Unlike the normal case, `(B ⧸ i(A))ᴳ` carries no group structure, and only `Bᴳ` acts on it.

## Main definitions

* `TauCeti.NonabelianH1.Cocycle.connecting`: the connecting cocycle `c_b` of an element `b` whose
  coset is invariant, with `i (c_b g) = b⁻¹ * g • b`.
* `TauCeti.NonabelianH1.invariantCosets`: the `G`-invariant left cosets `(B ⧸ f(A))ᴳ` of the
  range of an equivariant homomorphism `f`.
* `TauCeti.NonabelianH1.invariantCoset`: the coset map `Bᴳ → (B ⧸ f(A))ᴳ`.
* `TauCeti.NonabelianH1.connecting`: the connecting map `(B ⧸ i(A))ᴳ → H¹(G, A)`.
* `TauCeti.NonabelianH1.connectingEquiv`: the bijection from the invariant cosets modulo `Bᴳ` to
  the kernel of `H¹(G, A) → H¹(G, B)`.

## Main results

* `TauCeti.NonabelianH1.mk_connecting_eq_mk_connecting_iff`: two connecting cocycles are
  cohomologous exactly when their lifts satisfy `b' = t * b * i a` with `t` fixed by `G`.
* `TauCeti.NonabelianH1.mk_eq_one_iff_exists_mul_mem_fixedPoints`: a cocycle of `A` that becomes
  the coboundary of `b` in `B` has trivial class exactly when `b i(A)` contains a fixed point.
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

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.5.4, the exact sequence associated to a
  subgroup, and its Corollary 1: the kernel of `H¹(G, A) → H¹(G, B)` is `(B ⧸ A)ᴳ` modulo `Bᴳ`.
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

end InvariantCosets

variable {G A B : Type*} [Group G] [TopologicalSpace G]
  [Group A] [TopologicalSpace A] [MulDistribMulAction G A]
  [Group B] [TopologicalSpace B] [MulDistribMulAction G B]
  {i : A →ₜ* B} (h : ∀ (g : G) (a : A), i (ContinuousMonoidHom.id G g • a) = g • i a)

include h in
/-- The equivariance of `i`, from the compatibility `h` of the pair `(ContinuousMonoidHom.id G, i)`
taken by `TauCeti.NonabelianH1.map`. -/
protected theorem map_smul (g : G) (a : A) : i (g • a) = g • i a := by
  simpa using h g a

include h in
/-- Let `c` be a cocycle of `A` whose image in `B` is the coboundary `g ↦ b⁻¹ * g • b`. Its class is
the base point exactly when the coset `b i(A)` contains a fixed point of `B`. The action on `B` need
not be continuous. -/
theorem mk_eq_one_iff_exists_mul_mem_fixedPoints (hi : Function.Injective i) {c : Cocycle G A}
    {b : B} (hc : ∀ g, i (c g) = b⁻¹ * g • b) :
    mk c = 1 ↔ ∃ a : A, b * i a ∈ FixedPoints.subgroup G B := by
  rw [mk_eq_one_iff, (Equiv.inv A).exists_congr_left]
  refine exists_congr fun a ↦ forall_congr' fun g ↦ ?_
  rw [← hi.eq_iff, hc, Equiv.inv_symm, Equiv.inv_apply, inv_inv, map_mul,
    NonabelianH1.map_smul h, map_inv, smul_inv', smul_mul', inv_mul_eq_iff_eq_mul, ← mul_assoc,
    eq_mul_inv_iff_mul_eq]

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
  exact mk_eq_one_iff_exists_mul_mem_fixedPoints h hi.injective (Cocycle.apply_connecting h hi hb)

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

/-- **Exactness at `(B ⧸ i(A))ᴳ`**: the connecting map sends an invariant coset to the base point
exactly when the coset has a representative fixed by `G`. -/
theorem connecting_eq_one_iff {q : invariantCosets (i : A →* B) (NonabelianH1.map_smul h)} :
    connecting h hi q = 1 ↔
      q ∈ Set.range (invariantCoset (i : A →* B) (NonabelianH1.map_smul h)) := by
  refine ⟨fun hq ↦ ?_, fun ⟨t, ht⟩ ↦ ht ▸ connecting_invariantCoset h hi t⟩
  rw [connecting, mk_connecting_eq_one_iff] at hq
  obtain ⟨a, ha⟩ := hq
  refine ⟨⟨_, ha⟩, Subtype.ext ((QuotientGroup.eq.mpr (MonoidHom.mem_range.mpr ⟨a⁻¹, ?_⟩)).trans
    (QuotientGroup.out_eq' _))⟩
  simp

/-- **The fibres of the connecting map** are the orbits of `Bᴳ` acting on the invariant cosets by
left multiplication. -/
theorem connecting_eq_connecting_iff
    {q q' : invariantCosets (i : A →* B) (NonabelianH1.map_smul h)} :
    connecting h hi q = connecting h hi q' ↔
      ∃ t ∈ FixedPoints.subgroup G B,
        t • (q : B ⧸ (i : A →* B).range) = (q' : B ⧸ (i : A →* B).range) := by
  rw [connecting, connecting, mk_connecting_eq_mk_connecting_iff]
  refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
  conv_rhs => rw [← QuotientGroup.out_eq' (q : B ⧸ (i : A →* B).range),
    ← QuotientGroup.out_eq' (q' : B ⧸ (i : A →* B).range)]
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq, MonoidHom.mem_range,
    MonoidHom.coe_ofClass]
  exact exists_congr fun a ↦ by rw [eq_inv_mul_iff_mul_eq, eq_comm]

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
  rw [map_eq_one_iff_exists_connecting h hi]
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨⟨_, (mk_mem_invariantCosets_iff _ (NonabelianH1.map_smul h)).mpr fun g ↦ by
      simpa using hb g⟩,
      connecting_eq_mk h hi hb rfl⟩
  · rintro ⟨q, rfl⟩
    exact ⟨_, _, rfl⟩

/-- The connecting class of an invariant coset is killed in `H¹(G, B)`. -/
@[simp]
theorem map_connecting (q : invariantCosets (i : A →* B) (NonabelianH1.map_smul h)) :
    map (ContinuousMonoidHom.id G) i h (connecting h hi q) = 1 :=
  (map_eq_one_iff_mem_range_connecting h hi).mpr ⟨q, rfl⟩

/-- **Serre I.5.4, Corollary 1**: the connecting map induces a bijection from the invariant cosets
`(B ⧸ i(A))ᴳ` modulo `Bᴳ` to the kernel of `H¹(G, A) → H¹(G, B)`. For a normal subgroup with
quotient `C`, the next step of the sequence is
`TauCeti.NonabelianH1.IsGroupExtension.orbitRelQuotientEquiv`: `H¹(G, A)` modulo `Cᴳ` is in
bijection with the kernel of `H¹(G, B) → H¹(G, C)`. -/
noncomputable def connectingEquiv :
    MulAction.orbitRel.Quotient (FixedPoints.subgroup G B)
        (invariantCosets (i : A →* B) (NonabelianH1.map_smul h)) ≃
      {x : NonabelianH1 G A // map (ContinuousMonoidHom.id G) i h x = 1} :=
  (Quotient.congrRight fun q q' ↦ by
      rw [Setoid.ker_def, eq_comm, connecting_eq_connecting_iff, MulAction.orbitRel_apply,
        MulAction.mem_orbit_iff, Subtype.exists]
      simp only [exists_prop, Subtype.ext_iff, coe_smul_invariantCosets]).trans
    ((Setoid.quotientKerEquivRange (connecting h hi)).trans
      (Set.equivOfEq (t := {x | map (ContinuousMonoidHom.id G) i h x = 1}) (Set.ext fun _ ↦
        (map_eq_one_iff_mem_range_connecting h hi).symm)))

/-- The orbit of an invariant coset `q` goes to its connecting class. -/
@[simp]
theorem coe_connectingEquiv_mk
    (q : invariantCosets (i : A →* B) (NonabelianH1.map_smul h)) :
    (connectingEquiv h hi (Quotient.mk _ q) : NonabelianH1 G A) = connecting h hi q :=
  (rfl)

end NonabelianH1

end TauCeti
