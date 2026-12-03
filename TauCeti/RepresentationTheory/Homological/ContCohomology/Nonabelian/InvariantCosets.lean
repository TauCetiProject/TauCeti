/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.Quotient
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Basic

/-!
# The exact sequence of continuous nonabelian `H¹` for a subgroup

Let a group `G` with a topology act on topological groups `A` and `B` by automorphisms, and let
`i : A →ₜ* B` be a `G`-equivariant continuous homomorphism which is a topological embedding. The
image `i(A)` is a `G`-stable subgroup of `B`, but it need **not be normal**, so there is no quotient
group. The left coset space `B ⧸ i(A)` is still a set on which `G` acts, by `g • [b] = [g • b]`,
and this file proves that the sequence of pointed sets

`1 → Aᴳ → Bᴳ → (B ⧸ i(A))ᴳ → H¹(G, A) → H¹(G, B)`

is exact, and describes the fibres of the connecting map `(B ⧸ i(A))ᴳ → H¹(G, A)`.

A coset `[b]` is fixed by `G` exactly when `b⁻¹ * g • b` lies in `i(A)` for every `g`
(`TauCeti.NonabelianH1.mk_mem_invariantCosets_iff`). Then `g ↦ b⁻¹ * g • b` lifts uniquely to a
continuous cocycle `c_b` of `A`, the **connecting cocycle**
`TauCeti.NonabelianH1.Cocycle.connecting`.
Changing `b` to `b * i a` twists `c_b` by `a`, so its class depends only on the coset `[b]`, and
this defines the connecting map. No continuous section of `B → B ⧸ i(A)` is needed: continuity of
`c_b` comes from the embedding `i`.

* At `Aᴳ`: the map `Aᴳ → Bᴳ` is injective because `i` is.
* At `Bᴳ`: two fixed points of `B` have the same coset exactly when they differ by a fixed point
  of `A` (`TauCeti.NonabelianH1.invariantCoset_eq_invariantCoset_iff`).
* At `(B ⧸ i(A))ᴳ`: the class `δ q` is the base point exactly when the coset `q` has a fixed
  representative; more generally the fibres of `δ` are the orbits of `Bᴳ` acting on the cosets by
  left multiplication (`TauCeti.NonabelianH1.connecting_eq_connecting_iff`).
* At `H¹(G, A)`: a class is killed in `H¹(G, B)` exactly when it is a connecting class.

For a normal subgroup the same sequence is the beginning of the exact sequence of
`TauCeti/RepresentationTheory/Homological/ContCohomology/Nonabelian/ExactSequence.lean`. The
non-normal case is needed for the subgroup `U(ℚ_p) ≤ U(B_cris)` of points of a unipotent group:
the image of its connecting map is the set of crystalline classes in `H¹(G, U(ℚ_p))` (Kim, 2009).
Unlike the normal case, `(B ⧸ i(A))ᴳ` carries no group structure, and only `Bᴳ` acts on it.

## Main definitions

* `TauCeti.NonabelianH1.Cocycle.connecting`: the connecting cocycle `c_b` of an element `b` whose
  coset is invariant, with `i (c_b g) = b⁻¹ * g • b`.
* `TauCeti.NonabelianH1.invariantCosets`: the `G`-invariant left cosets `(B ⧸ i(A))ᴳ`.
* `TauCeti.NonabelianH1.invariantCoset`: the coset map `Bᴳ → (B ⧸ i(A))ᴳ`.
* `TauCeti.NonabelianH1.connecting`: the connecting map `(B ⧸ i(A))ᴳ → H¹(G, A)`.

## Main results

* `TauCeti.NonabelianH1.mk_connecting_eq_mk_connecting_iff`: two connecting cocycles are
  cohomologous exactly when their lifts satisfy `b' = t * b * i a` with `t` fixed by `G`.
* `TauCeti.NonabelianH1.mk_connecting_eq_one_iff`: a connecting class is the base point exactly
  when the coset `b i(A)` contains a fixed point of `B`.
* `TauCeti.NonabelianH1.map_eq_one_iff_exists_connecting`: a class of `H¹(G, A)` is killed in
  `H¹(G, B)` exactly when it is the class of a connecting cocycle.
* `TauCeti.NonabelianH1.invariantCoset_eq_invariantCoset_iff`: exactness at `Bᴳ`.
* `TauCeti.NonabelianH1.connecting_eq_one_iff`: exactness at `(B ⧸ i(A))ᴳ`.
* `TauCeti.NonabelianH1.connecting_eq_connecting_iff`: the fibres of the connecting map are the
  orbits of `Bᴳ`.
* `TauCeti.NonabelianH1.map_eq_one_iff_mem_range_connecting`: exactness at `H¹(G, A)`.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.5.4, the exact sequence associated to a
  subgroup.
* M. Kim, *The motivic fundamental group of `P¹ ∖ {0, 1, ∞}` and the theorem of Siegel*, Invent.
  Math. 161 (2005), §1.
* M. Kim, *The unipotent Albanese map and Selmer varieties for curves*, Publ. RIMS 45 (2009),
  §2.
-/

public section

open Topology

namespace TauCeti

namespace NonabelianH1

variable {G A B : Type*} [Group G] [TopologicalSpace G]
  [Group A] [TopologicalSpace A] [MulDistribMulAction G A]
  [Group B] [TopologicalSpace B] [MulDistribMulAction G B]
  {i : A →ₜ* B} (h : ∀ (g : G) (a : A), i (ContinuousMonoidHom.id G g • a) = g • i a)

section InvariantCosets

/-- The **`G`-invariant left cosets** `(B ⧸ i(A))ᴳ` of the range of an equivariant homomorphism
`i`, for the action `g • [b] = [g • b]` of `MonoidHom.quotientAction_range`. The range need not be
normal. -/
def invariantCosets : Set (B ⧸ (i : A →* B).range) :=
  haveI := MonoidHom.quotientAction_range (i : A →* B) h
  MulAction.fixedPoints G (B ⧸ (i : A →* B).range)

/-- The invariant cosets are the fixed points of the action of `G` on the cosets. -/
theorem invariantCosets_def :
    haveI := MonoidHom.quotientAction_range (i : A →* B) h
    invariantCosets h = MulAction.fixedPoints G (B ⧸ (i : A →* B).range) :=
  (rfl)

/-- The coset `[b]` is invariant exactly when `b⁻¹ * g • b` lies in `i(A)` for every `g`. -/
theorem mk_mem_invariantCosets_iff {b : B} :
    (b : B ⧸ (i : A →* B).range) ∈ invariantCosets h ↔ ∀ g : G, b⁻¹ * g • b ∈ Set.range i := by
  have := MonoidHom.quotientAction_range (i : A →* B) h
  simp only [invariantCosets_def, MulAction.mem_fixedPoints, MulAction.Quotient.smul_mk]
  refine forall_congr' fun g ↦ ?_
  rw [eq_comm, QuotientGroup.eq, MonoidHom.mem_range, MonoidHom.coe_ofClass, Set.mem_range]

/-- The **coset map** `Bᴳ → (B ⧸ i(A))ᴳ`, sending a fixed point of `B` to its left coset. -/
def invariantCoset (b : FixedPoints.subgroup G B) : invariantCosets h :=
  ⟨(b : B), (mk_mem_invariantCosets_iff h).mpr fun g ↦ ⟨1, by simp [b.property g]⟩⟩

/-- The coset map sends a fixed point `b` to its coset `[b]`. -/
@[simp]
theorem coe_invariantCoset (b : FixedPoints.subgroup G B) :
    (invariantCoset h b : B ⧸ (i : A →* B).range) = ((b : B) : B ⧸ (i : A →* B).range) :=
  (rfl)

/-- **The fibres of the coset map `Bᴳ → (B ⧸ i(A))ᴳ`** are the orbits of `Aᴳ` acting by right
multiplication through `i`. -/
theorem invariantCoset_eq_invariantCoset_iff (hinj : Function.Injective i)
    {b b' : FixedPoints.subgroup G B} :
    invariantCoset h b = invariantCoset h b' ↔
      ∃ a ∈ FixedPoints.subgroup G A, (b : B) * i a = b' := by
  have h' : ∀ (g : G) (a : A), i (g • a) = g • i a := h
  have hb : ∀ g : G, g • (b : B) = b := b.property
  have hb' : ∀ g : G, g • (b' : B) = b' := b'.property
  rw [Subtype.ext_iff, coe_invariantCoset, coe_invariantCoset, QuotientGroup.eq,
    MonoidHom.mem_range, MonoidHom.coe_ofClass]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨a, fun g ↦ hinj ?_, by rw [ha, mul_inv_cancel_left]⟩,
    fun ⟨a, _, ha⟩ ↦ ⟨a, by rw [← ha, inv_mul_cancel_left]⟩⟩
  rw [h', ha, smul_mul', smul_inv', hb, hb']

/-- **Exactness at `Bᴳ`**: a fixed point of `B` has the base coset `[1]` exactly when it comes from
a fixed point of `A`. -/
theorem invariantCoset_eq_invariantCoset_one_iff (hinj : Function.Injective i)
    {b : FixedPoints.subgroup G B} :
    invariantCoset h b = invariantCoset h 1 ↔ ∃ a ∈ FixedPoints.subgroup G A, i a = b := by
  rw [eq_comm, invariantCoset_eq_invariantCoset_iff h hinj]
  simp

end InvariantCosets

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
  have hfix' : ∀ g : G, g • b = b := hfix
  exact ((eq_connecting_iff h hi hb).mpr fun g ↦ by simp [hfix']).symm

/-- The image in `B` of the connecting cocycle of `b` is the twist of the trivial cocycle by `b`,
the coboundary `g ↦ b⁻¹ * g • b`. -/
@[simp]
theorem map_connecting :
    (connecting h hi b hb).map (ContinuousMonoidHom.id G) i h = (1 : Cocycle G B).twist b :=
  map_liftOfMemRange i hi h _ _

/-- **Change of lift**: replacing `b` by `b * i a` twists the connecting cocycle by `a`. -/
theorem connecting_mul_apply (a : A) (hba : ∀ g : G, (b * i a)⁻¹ * g • (b * i a) ∈ Set.range i)
    (g : G) : connecting h hi (b * i a) hba g = a⁻¹ * connecting h hi b hb g * g • a := by
  have h' : ∀ (g : G) (a : A), i (g • a) = g • i a := h
  exact hi.injective <| by simp [h', smul_mul', mul_assoc]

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

/-- **Trivial connecting classes**: the connecting class of `b` is the base point exactly when the
coset `b i(A)` contains a fixed point of `B`. -/
theorem mk_connecting_eq_one_iff :
    mk (Cocycle.connecting h hi b hb) = 1 ↔ ∃ a : A, b * i a ∈ FixedPoints.subgroup G B := by
  have h' : ∀ (g : G) (a : A), i (g • a) = g • i a := h
  rw [mk_eq_one_iff]
  constructor
  · -- From `b⁻¹ * g • b = (i a)⁻¹ * g • i a`, the element `b * (i a)⁻¹` is fixed.
    rintro ⟨a, ha⟩
    refine ⟨a⁻¹, fun g ↦ ?_⟩
    have hg := congrArg i (ha g)
    rw [Cocycle.apply_connecting, map_mul, map_inv, h'] at hg
    have hgb : g • b = b * ((i a)⁻¹ * g • i a) := by
      rw [← hg]
      group
    rw [smul_mul', map_inv, smul_inv', hgb]
    group
  · -- If `b * i a` is fixed, the connecting cocycle is the coboundary of `a⁻¹`.
    rintro ⟨a, ha⟩
    refine ⟨a⁻¹, fun g ↦ hi.injective ?_⟩
    have hgb : g • b = b * i a * (g • i a)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, ← smul_mul']
      exact ha g
    rw [Cocycle.apply_connecting, inv_inv, map_mul, h', map_inv, smul_inv', hgb]
    group

/-- **Fibres of the connecting class**: the connecting classes of `b` and `b'` agree exactly when
`b' = t * b * i a` for a fixed point `t` of `B` and some `a : A`. -/
theorem mk_connecting_eq_mk_connecting_iff {b' : B}
    (hb' : ∀ g : G, b'⁻¹ * g • b' ∈ Set.range i) :
    mk (Cocycle.connecting h hi b hb) = mk (Cocycle.connecting h hi b' hb') ↔
      ∃ t ∈ FixedPoints.subgroup G B, ∃ a : A, b' = t * b * i a := by
  have h' : ∀ (g : G) (a : A), i (g • a) = g • i a := h
  rw [mk_eq_mk_iff]
  constructor
  · -- From `b'⁻¹ * g • b' = (i a)⁻¹ * b⁻¹ * g • b * g • i a`, `t = b' * (i a)⁻¹ * b⁻¹` is fixed.
    rintro ⟨a, ha⟩
    refine ⟨b' * (i a)⁻¹ * b⁻¹, fun g ↦ ?_, a, by group⟩
    have hg := congrArg i (ha g)
    rw [Cocycle.apply_connecting, map_mul, map_mul, map_inv, h', Cocycle.apply_connecting] at hg
    have hgb' : g • b' = b' * ((i a)⁻¹ * (b⁻¹ * g • b) * g • i a) := by
      rw [← hg]
      group
    rw [smul_mul', smul_mul', smul_inv', smul_inv', hgb']
    group
  · rintro ⟨t, ht, a, rfl⟩
    have ht' : ∀ g : G, g • t = t := ht
    refine ⟨a, fun g ↦ hi.injective ?_⟩
    simp only [Cocycle.apply_connecting, map_mul, map_inv, h', smul_mul', ht']
    group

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
of the connecting cocycle `g ↦ b⁻¹ * g • b` (`TauCeti.NonabelianH1.connecting_eq`). -/
noncomputable def connecting (q : invariantCosets h) : NonabelianH1 G A :=
  mk (Cocycle.connecting h hi (q : B ⧸ (i : A →* B).range).out
    ((mk_mem_invariantCosets_iff h).mp (by rw [QuotientGroup.out_eq']; exact q.property)))

/-- The connecting map on a representative: `δ [b]` is the class of the connecting cocycle of any
representative `b`. -/
theorem connecting_eq {q : invariantCosets h} (hbq : (b : B ⧸ (i : A →* B).range) = q) :
    connecting h hi q = mk (Cocycle.connecting h hi b hb) :=
  mk_connecting_eq_of_mk_eq h hi _ hb (by rw [QuotientGroup.out_eq', hbq])

/-- The connecting map sends the coset of a fixed point of `B` to the base point. -/
@[simp]
theorem connecting_invariantCoset (t : FixedPoints.subgroup G B) :
    connecting h hi (invariantCoset h t) = 1 := by
  have ht : ∀ g : G, g • (t : B) = t := t.property
  rw [connecting_eq h hi (b := t) (fun g ↦ ⟨1, by simp [ht]⟩) rfl]
  exact (congrArg mk (Cocycle.connecting_eq_one h hi _ t.property)).trans mk_one

/-- **Exactness at `(B ⧸ i(A))ᴳ`**: the connecting map sends an invariant coset to the base point
exactly when the coset has a representative fixed by `G`. -/
theorem connecting_eq_one_iff {q : invariantCosets h} :
    connecting h hi q = 1 ↔ q ∈ Set.range (invariantCoset h) := by
  refine ⟨fun hq ↦ ?_, fun ⟨t, ht⟩ ↦ ht ▸ connecting_invariantCoset h hi t⟩
  rw [connecting, mk_connecting_eq_one_iff] at hq
  obtain ⟨a, ha⟩ := hq
  refine ⟨⟨_, ha⟩, Subtype.ext ((QuotientGroup.eq.mpr (MonoidHom.mem_range.mpr ⟨a⁻¹, ?_⟩)).trans
    (QuotientGroup.out_eq' _))⟩
  simp

/-- **The fibres of the connecting map** are the orbits of `Bᴳ` acting on the invariant cosets by
left multiplication. -/
theorem connecting_eq_connecting_iff {q q' : invariantCosets h} :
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

/-- **Exactness at `H¹(G, A)`**: a class is killed in `H¹(G, B)` exactly when it is in the image of
the connecting map. -/
theorem map_eq_one_iff_mem_range_connecting {x : NonabelianH1 G A} :
    map (ContinuousMonoidHom.id G) i h x = 1 ↔ x ∈ Set.range (connecting h hi) := by
  rw [map_eq_one_iff_exists_connecting h hi]
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨⟨_, (mk_mem_invariantCosets_iff h).mpr hb⟩, connecting_eq h hi hb rfl⟩
  · rintro ⟨q, rfl⟩
    exact ⟨_, _, rfl⟩

end NonabelianH1

end TauCeti
