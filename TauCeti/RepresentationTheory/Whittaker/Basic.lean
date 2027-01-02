/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import TauCeti.Algebra.Group.Subgroup.Pointwise

/-!
# Whittaker data

Let `G` be the group of rational points of a quasi-split connected reductive group over a local
field `F`. A *Whittaker datum* of `G` is a `G`-conjugacy class of pairs `(B, ϑ)`, where `B` is a
Borel subgroup over `F` with unipotent radical `U` and `ϑ : U(F) → ℂˣ` is a continuous unitary
character that is *generic*: nontrivial on every relative simple root subgroup. Whittaker data
normalize the labelling of `L`-packets.

The Borel subgroups over `F` form one `G`-conjugacy class, and `B` and `U` determine each other,
as `B` is the normalizer of `U`. So a Whittaker datum only depends on the topological group `G`,
on one subgroup `U` and on the family `S` of simple root subgroups in it. This file defines
Whittaker data for any topological group `G` with a subgroup `U` and a family `S` of subgroups,
and proves that they are the generic characters of `U` up to conjugation by the normalizer of `U`.

## Main declarations

* `TauCeti.SubgroupCharacter`: the pairs `(V, ϑ)` of a subgroup `V` of `G` and a continuous
  unitary character `ϑ` of `V`, with the conjugation action of `G`.
* `TauCeti.SubgroupCharacter.IsGeneric`: `ϑ` is nontrivial on every member of a family of
  subgroups.
* `TauCeti.genericCharacters`: the `G`-stable set of conjugates of the pairs `(U, ϑ)` with `ϑ`
  generic.
* `TauCeti.WhittakerDatum`: the conjugacy classes in it.
* `TauCeti.WhittakerDatum.lift`: functions on the pairs that are invariant under conjugation
  descend to the Whittaker data.
* `TauCeti.WhittakerDatum.exists_eq_mk`, `TauCeti.WhittakerDatum.mk_eq_mk_iff`: a Whittaker datum
  is a generic character of `U` up to conjugation by the normalizer of `U`.

## References

* W. T. Gan, B. H. Gross, D. Prasad, *Symplectic local root numbers, central critical L-values,
  and restriction problems in the representation theory of classical groups*, Astérisque 346
  (2012), §9.
* T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), §5.4.
-/

public section

open scoped Pointwise

namespace TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G] {ι : Type*}

variable (G) in
/-- A pair `(V, ϑ)` of a subgroup `V` of `G` and a continuous unitary character `ϑ` of `V`. -/
structure SubgroupCharacter where
  /-- The subgroup on which the character is defined. -/
  toSubgroup : Subgroup G
  /-- The continuous unitary character. -/
  char : toSubgroup →ₜ* Circle

namespace SubgroupCharacter

/-- Two pairs are equal if the subgroups are equal and the characters have the same values. -/
@[ext]
theorem ext {p q : SubgroupCharacter G} (h : p.toSubgroup = q.toSubgroup)
    (h' : ∀ (x : G) (hp : x ∈ p.toSubgroup) (hq : x ∈ q.toSubgroup),
      p.char ⟨x, hp⟩ = q.char ⟨x, hq⟩) : p = q := by
  obtain ⟨V, ϑ⟩ := p
  obtain ⟨W, η⟩ := q
  obtain rfl : V = W := h
  exact congrArg _ (ContinuousMonoidHom.ext fun x ↦ h' x x.property x.property)

section Action

variable [IsTopologicalGroup G]

/-- The conjugate of `(V, ϑ)` by `g` is `(gVg⁻¹, x ↦ ϑ (g⁻¹xg))`. -/
instance : SMul G (SubgroupCharacter G) where
  smul g p :=
    { toSubgroup := MulAut.conj g • p.toSubgroup
      char :=
        { toFun x := p.char ⟨g⁻¹ * x * g, (mem_conj_smul _ _ _).1 x.property⟩
          map_one' := (congrArg p.char (Subtype.ext (by simp))).trans (map_one _)
          map_mul' x y :=
            (congrArg p.char (Subtype.ext (by simp [mul_assoc]))).trans (map_mul _ _ _)
          continuous_toFun := p.char.continuous_toFun.comp <|
            ((continuous_const.mul continuous_subtypeVal).mul continuous_const).subtype_mk _ } }

@[simp]
theorem smul_toSubgroup (g : G) (p : SubgroupCharacter G) :
    (g • p).toSubgroup = MulAut.conj g • p.toSubgroup :=
  (rfl)

/-- An element lies in the subgroup of `g • p` exactly when its conjugate by `g⁻¹` lies in the
subgroup of `p`. -/
theorem mem_smul_toSubgroup_iff {g x : G} {p : SubgroupCharacter G} :
    x ∈ (g • p).toSubgroup ↔ g⁻¹ * x * g ∈ p.toSubgroup := by
  rw [smul_toSubgroup, mem_conj_smul]

/-- The value of the conjugate character at `x` is the value of the character at `g⁻¹xg`. -/
@[simp]
theorem smul_char_apply (g : G) (p : SubgroupCharacter G) (x : (g • p).toSubgroup) :
    (g • p).char x = p.char ⟨g⁻¹ * x * g, mem_smul_toSubgroup_iff.1 x.property⟩ :=
  (rfl)

instance : MulAction G (SubgroupCharacter G) where
  one_smul p := by
    ext x hp hq
    · simp
    · rw [smul_char_apply]
      simp
  mul_smul g h p := by
    ext x hp hq
    · simp [mul_smul]
    · simp only [smul_char_apply]
      exact congrArg _ (Subtype.ext (by simp [mul_assoc]))

/-- Conjugation by `g` carries `(V, ϑ)` to `(V, η)` exactly when `g` normalizes `V` and
`η (gxg⁻¹) = ϑ x` on `V`. -/
theorem smul_mk_eq_mk_iff {V : Subgroup G} {ϑ η : V →ₜ* Circle} {g : G} :
    g • mk V ϑ = mk V η ↔ ∃ hg : g ∈ Subgroup.normalizer (V : Set G),
      ∀ x : V, η ⟨g * x * g⁻¹, (Subgroup.mem_normalizer_iff.1 hg x).1 x.property⟩ = ϑ x := by
  have hmap : g ∈ Subgroup.normalizer (V : Set G) ↔ (g • mk V ϑ).toSubgroup = V := by
    rw [Subgroup.mem_normalizer_iff_map_conj_eq, smul_toSubgroup, ← map_conj_eq_conj_smul]
  constructor
  · intro h
    have hg := hmap.2 (congrArg toSubgroup h)
    refine ⟨hg, fun x ↦ ?_⟩
    have hx := (Subgroup.mem_normalizer_iff.1 hg x).1 x.property
    have key (p : SubgroupCharacter G) (hp : p = mk V η) (hx' : g * x * g⁻¹ ∈ p.toSubgroup) :
        p.char ⟨g * x * g⁻¹, hx'⟩ = η ⟨g * x * g⁻¹, hx⟩ := by
      subst hp
      rfl
    rw [← key _ h (h ▸ hx), smul_char_apply]
    exact congrArg ϑ (Subtype.ext (by simp [mul_assoc]))
  · rintro ⟨hg, h⟩
    refine ext (hmap.1 hg) fun x hp hq ↦ ?_
    rw [smul_char_apply]
    exact (h ⟨g⁻¹ * x * g, mem_smul_toSubgroup_iff.1 hp⟩).symm.trans
      (congrArg η (a₂ := ⟨x, hq⟩) (Subtype.ext (by simp [mul_assoc])))

end Action

/-- A character of a subgroup `V` is *generic* with respect to a family `S` of subgroups if it is
nontrivial on `V ⊓ S i` for every `i`. In the application, `V` is the unipotent radical of a Borel
subgroup and the `S i` are the relative simple root subgroups in it. -/
def IsGeneric (S : ι → Subgroup G) (p : SubgroupCharacter G) : Prop :=
  ∀ i, ∃ x : p.toSubgroup, (x : G) ∈ S i ∧ p.char x ≠ 1

theorem isGeneric_def {S : ι → Subgroup G} {p : SubgroupCharacter G} :
    p.IsGeneric S ↔ ∀ i, ∃ x : p.toSubgroup, (x : G) ∈ S i ∧ p.char x ≠ 1 :=
  Iff.rfl

/-- For the empty family, as for a torus, every character is generic. -/
theorem isGeneric_of_isEmpty [IsEmpty ι] (S : ι → Subgroup G) (p : SubgroupCharacter G) :
    p.IsGeneric S :=
  fun i ↦ isEmptyElim i

/-- The trivial character is not generic if the family is nonempty. -/
theorem not_isGeneric_one [Nonempty ι] (S : ι → Subgroup G) (V : Subgroup G) :
    ¬ (mk V 1).IsGeneric S := fun h ↦
  let ⟨_, _, hx⟩ := h (Classical.arbitrary ι)
  hx rfl

/-- Genericity is compatible with conjugation of the character and of the family together. -/
@[simp]
theorem isGeneric_smul_iff [IsTopologicalGroup G] {S : ι → Subgroup G}
    {p : SubgroupCharacter G} {g : G} :
    (g • p).IsGeneric (fun i ↦ MulAut.conj g • S i) ↔ p.IsGeneric S := by
  refine forall_congr' fun i ↦ ⟨?_, ?_⟩
  · rintro ⟨x, hx, h⟩
    rw [smul_char_apply] at h
    exact ⟨_, (mem_conj_smul _ _ _).1 hx, h⟩
  · rintro ⟨x, hx, h⟩
    refine ⟨⟨g * x * g⁻¹, mem_smul_toSubgroup_iff.2 (by simp [mul_assoc])⟩, ?_, ?_⟩
    · rw [mem_conj_smul]
      simpa [mul_assoc] using hx
    · rw [smul_char_apply]
      simpa [mul_assoc] using h

end SubgroupCharacter

variable [IsTopologicalGroup G] (U : Subgroup G) (S : ι → Subgroup G)

/-- The conjugates under `G` of the pairs `(U, ϑ)` with `ϑ` generic. If `U` is the unipotent
radical of a Borel subgroup over `F` of a quasi-split group, with simple root subgroups `S i`,
these are all the pairs of the unipotent radical of a Borel subgroup over `F` and a generic
character of it. -/
def genericCharacters : SubMulAction G (SubgroupCharacter G) where
  carrier := {p | ∃ (g : G) (ϑ : U →ₜ* Circle), (SubgroupCharacter.mk U ϑ).IsGeneric S ∧
    g • SubgroupCharacter.mk U ϑ = p}
  smul_mem' h := by
    rintro _ ⟨g, ϑ, hϑ, rfl⟩
    exact ⟨h * g, ϑ, hϑ, mul_smul ..⟩

variable {U S} in
theorem mem_genericCharacters_iff {p : SubgroupCharacter G} :
    p ∈ genericCharacters U S ↔ ∃ (g : G) (ϑ : U →ₜ* Circle),
      (SubgroupCharacter.mk U ϑ).IsGeneric S ∧ g • SubgroupCharacter.mk U ϑ = p :=
  Iff.rfl

/-- A **Whittaker datum** of `G`, with respect to a subgroup `U` with simple root subgroups `S i`:
a `G`-conjugacy class of pairs `(V, ϑ)` with `V` a conjugate of `U` and `ϑ` a generic continuous
unitary character of `V`. -/
def WhittakerDatum : Type _ :=
  MulAction.orbitRel.Quotient G (genericCharacters U S)

namespace WhittakerDatum

variable {U S}

/-- The Whittaker datum of a pair `(V, ϑ)`. -/
def ofPair (p : genericCharacters U S) : WhittakerDatum U S :=
  Quotient.mk _ p

theorem ofPair_surjective : Function.Surjective (ofPair (U := U) (S := S)) :=
  Quotient.mk_surjective

/-- Two pairs define the same Whittaker datum exactly when they are conjugate. -/
theorem ofPair_eq_ofPair_iff {p q : genericCharacters U S} :
    ofPair p = ofPair q ↔ ∃ g : G, g • (p : SubgroupCharacter G) = q := by
  refine eq_comm.trans (Quotient.eq.trans ?_)
  rw [MulAction.orbitRel_apply]
  exact exists_congr fun g ↦ Subtype.ext_iff

@[simp]
theorem ofPair_smul (g : G) (p : genericCharacters U S) : ofPair (g • p) = ofPair p :=
  (ofPair_eq_ofPair_iff.2 ⟨g, rfl⟩).symm

/-- A function on the pairs `(V, ϑ)` that is invariant under conjugation descends to the Whittaker
data. -/
def lift {α : Sort*} (f : genericCharacters U S → α) (hf : ∀ (g : G) p, f (g • p) = f p) :
    WhittakerDatum U S → α :=
  Quotient.lift f fun p q h ↦ by
    obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.1 h
    exact hf g q

@[simp]
theorem lift_ofPair {α : Sort*} (f : genericCharacters U S → α) (hf : ∀ (g : G) p, f (g • p) = f p)
    (p : genericCharacters U S) : lift f hf (ofPair p) = f p :=
  (rfl)

/-- The Whittaker datum of a generic character of `U`. -/
def mk (ϑ : U →ₜ* Circle) (hϑ : (SubgroupCharacter.mk U ϑ).IsGeneric S) : WhittakerDatum U S :=
  ofPair ⟨SubgroupCharacter.mk U ϑ, 1, ϑ, hϑ, one_smul ..⟩

theorem mk_def (ϑ : U →ₜ* Circle) (hϑ : (SubgroupCharacter.mk U ϑ).IsGeneric S) :
    mk ϑ hϑ = ofPair ⟨SubgroupCharacter.mk U ϑ,
      mem_genericCharacters_iff.2 ⟨1, ϑ, hϑ, one_smul ..⟩⟩ :=
  (rfl)

/-- Every Whittaker datum is represented by a generic character of `U`. -/
theorem exists_eq_mk (w : WhittakerDatum U S) :
    ∃ (ϑ : U →ₜ* Circle) (hϑ : (SubgroupCharacter.mk U ϑ).IsGeneric S), w = mk ϑ hϑ := by
  obtain ⟨⟨_, g, ϑ, hϑ, rfl⟩, rfl⟩ := ofPair_surjective w
  exact ⟨ϑ, hϑ, (ofPair_eq_ofPair_iff.2 ⟨g, rfl⟩).symm⟩

/-- Two generic characters of `U` define the same Whittaker datum exactly when they are conjugate
under the normalizer of `U`, which is the Borel subgroup in the application. -/
theorem mk_eq_mk_iff {ϑ η : U →ₜ* Circle} {hϑ : (SubgroupCharacter.mk U ϑ).IsGeneric S}
    {hη : (SubgroupCharacter.mk U η).IsGeneric S} :
    mk ϑ hϑ = mk η hη ↔ ∃ g, ∃ hg : g ∈ Subgroup.normalizer (U : Set G),
      ∀ x : U, η ⟨g * x * g⁻¹, (Subgroup.mem_normalizer_iff.1 hg x).1 x.property⟩ = ϑ x := by
  rw [mk, mk, ofPair_eq_ofPair_iff]
  exact exists_congr fun g ↦ SubgroupCharacter.smul_mk_eq_mk_iff

/-- There is a Whittaker datum exactly when `U` has a generic character. -/
theorem nonempty_iff : Nonempty (WhittakerDatum U S) ↔
    ∃ ϑ : U →ₜ* Circle, (SubgroupCharacter.mk U ϑ).IsGeneric S :=
  ⟨fun ⟨w⟩ ↦ let ⟨ϑ, hϑ, _⟩ := exists_eq_mk w; ⟨ϑ, hϑ⟩, fun ⟨ϑ, hϑ⟩ ↦ ⟨mk ϑ hϑ⟩⟩

end WhittakerDatum

end TauCeti
