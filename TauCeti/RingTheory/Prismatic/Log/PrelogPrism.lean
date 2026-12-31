/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.Log.Basic
public import TauCeti.RingTheory.Prismatic.Hom
public import TauCeti.RingTheory.Prismatic.Rigidity

/-!
# Prelog prisms

Fix a prime `p`. A *prelog prism* `(A, I, M)` (Koshikawa, Definition 3.3) is a `δ_log`-ring
`(A, α : M →* A, δ_log)` together with an ideal `I` of `A` such that `(A, I)` is a prism: `I`
defines an effective Cartier divisor, `A` is derived `(p, I)`-complete and `p ∈ I + φ(I) A`.
No condition is imposed on the monoid `M`. A prelog prism `P` is *bounded* if its underlying prism
is (`P.IsBounded`), and of *rank one* if `δ_log = 0` (`P.IsRankOne`); these are the predicates
`TauCeti.Prism.IsBounded` and `TauCeti.DeltaLogStructure.IsRankOne` of the underlying prism and
`δ_log`-structure. A map of prelog prisms is a map of
`δ_log`-rings whose ring homomorphism carries the ideal of the source into that of the target;
it is in particular a map of the underlying prisms, so by rigidity of prisms (Bhatt and Scholze,
Lemma 3.5) the source ideal generates the target ideal.

Prelog prisms are the base objects of logarithmic prismatic cohomology: prelog prismatic
envelopes are prelog prisms, the relative log prismatic site of a log formal scheme is built over
a bounded prelog prism, and log prisms are the log structures associated with bounded prelog
prisms.

Since the prism condition only involves the underlying `δ`-ring, rigidity passes to prelog
prisms. For a prelog prism `(A, I, M)` and a `δ`-algebra `B` over `A` which is derived
`(p, I B)`-complete, `(B, I B, M)`, with the composite prelog structure and the base-changed
`δ_log`, is a prelog prism exactly when `B` has no `I`-torsion
(`TauCeti.PrelogPrism.exists_ideal_eq_map_iff`).

The basic examples on a prism `(A, I)` are the trivial log structure `Aˣ → A` with its unique
`δ_log`-structure, and the rank-one charts with `δ ∘ α = 0`, among them the zero chart
`ℕ → A`, `1 ↦ 0`. When the monoid is trivial, prelog prisms are exactly prisms.

## Main definitions

* `TauCeti.PrelogPrism p α`: a prelog prism structure on the prelog `δ`-ring `α : M →* A`.
* `TauCeti.PrelogPrism.Hom`: maps of prelog prisms, with identities and composition, and
  `TauCeti.PrelogPrism.Hom.toPrismHom`, the underlying map of prisms.
* `TauCeti.PrelogPrism.prismEquivOfSubsingleton`: over a trivial monoid, prelog prisms are prisms.
* `TauCeti.PrelogPrism.ofDeltaEqZero`: the rank-one prelog prism of a prism and a prelog structure
  on which `δ` vanishes.
* `TauCeti.PrelogPrism.zeroChart`: the rank-one zero chart `ℕ → A`, `1 ↦ 0`, on a prism.
* `TauCeti.PrelogPrism.units`: the trivial log structure `Aˣ → A` on a prism, and
  `TauCeti.PrelogPrism.Hom.units`, its functoriality in maps of prisms.
* `TauCeti.PrelogPrism.baseChange`: the prelog prism `(B, I B, M)` of a `δ`-algebra `B` over `A`
  without `I`-torsion, with `TauCeti.PrelogPrism.toBaseChange`.

## Main results

* `TauCeti.PrelogPrism.Hom.map_ideal_eq`: rigidity, `I B = J` for a map of prelog prisms.
* `TauCeti.PrelogPrism.exists_ideal_eq_map_iff`: `(B, I B, M)` is a prelog prism exactly when
  `B` has no `I`-torsion.

## References

* T. Koshikawa, *Logarithmic prismatic cohomology I*, §3, Definition 3.3 and Example 3.4.
* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022), §3,
  Lemma 3.5.
-/

public section

namespace TauCeti

open DeltaRing

variable {p : ℕ} [Fact p.Prime]

/-- A **prelog prism** (Koshikawa, Definition 3.3): a `δ_log`-structure on the prelog `δ`-ring
`α : M →* A` together with a prism structure `(A, I)` on the underlying `δ`-ring. -/
structure PrelogPrism (p : ℕ) [Fact p.Prime] {A M : Type*} [CommRing A] [DeltaRing p A]
    [Monoid M] (α : M →* A) extends DeltaLogStructure p α, Prism p A

namespace PrelogPrism

variable {A B C D M N L K : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
  [DeltaRing p A] [DeltaRing p B] [DeltaRing p C] [DeltaRing p D] [Monoid M] [Monoid N]
  [Monoid L] [Monoid K] {α : M →* A} {β : N →* B} {γ : L →* C} {κ : K →* D}

/-- Two prelog prisms on the same prelog `δ`-ring are equal when their `δ_log`-operations and
their ideals agree. -/
@[ext]
theorem ext {P Q : PrelogPrism p α} (hδ : P.deltaLog = Q.deltaLog) (hI : P.ideal = Q.ideal) :
    P = Q := by
  obtain ⟨D, P⟩ := P
  obtain ⟨E, Q⟩ := Q
  obtain rfl : D = E := DeltaLogStructure.ext hδ
  obtain rfl : P = Q := Prism.ext hI
  rfl

section Maps

/-- A **map of prelog prisms** `(A, I, M) → (B, J, N)` (Koshikawa, Definition 3.3): a morphism of
`δ_log`-rings whose ring homomorphism carries `I` into `J`. -/
structure Hom (P : PrelogPrism p α) (Q : PrelogPrism p β) extends
    DeltaLogStructure.Hom P.toDeltaLogStructure Q.toDeltaLogStructure where
  /-- The ideal of the source is carried into the ideal of the target. -/
  map_ideal_le : P.ideal.map ringHom ≤ Q.ideal

namespace Hom

variable {P : PrelogPrism p α} {Q : PrelogPrism p β} {R : PrelogPrism p γ}
  {S : PrelogPrism p κ}

/-- Two maps of prelog prisms are equal when their ring and monoid homomorphisms are. -/
@[ext]
theorem ext {f g : Hom P Q} (hr : f.ringHom = g.ringHom) (hm : f.monoidHom = g.monoidHom) :
    f = g := by
  obtain ⟨f, hf⟩ := f
  obtain ⟨g, hg⟩ := g
  obtain rfl : f = g := DeltaLogStructure.Hom.ext hr hm
  rfl

/-- The map of prisms underlying a map of prelog prisms. -/
def toPrismHom (f : Hom P Q) : Prism.Hom P.toPrism Q.toPrism where
  toRingHom := f.ringHom
  isDeltaMap := ⟨f.map_delta⟩
  map_ideal_le := f.map_ideal_le

@[simp]
theorem toPrismHom_toRingHom (f : Hom P Q) : f.toPrismHom.toRingHom = f.ringHom :=
  (rfl)

@[simp]
theorem toPrismHom_apply (f : Hom P Q) (x : A) : f.toPrismHom x = f.ringHom x :=
  (rfl)

/-- A map of prelog prisms carries the ideal of the source into the ideal of the target. -/
theorem map_mem (f : Hom P Q) {x : A} (hx : x ∈ P.ideal) : f.ringHom x ∈ Q.ideal :=
  f.map_ideal_le (Ideal.mem_map_of_mem _ hx)

/-- **Rigidity** (Bhatt and Scholze, Lemma 3.5): a map of prelog prisms `(A, I, M) → (B, J, N)`
has `I B = J`. -/
@[simp]
theorem map_ideal_eq (f : Hom P Q) : P.ideal.map f.ringHom = Q.ideal :=
  f.toPrismHom.map_ideal_eq

/-- The identity map of a prelog prism. -/
protected def id (P : PrelogPrism p α) : Hom P P where
  toHom := DeltaLogStructure.Hom.id P.toDeltaLogStructure
  map_ideal_le := by rw [DeltaLogStructure.Hom.id_ringHom, Ideal.map_id]

theorem id_toHom (P : PrelogPrism p α) :
    (Hom.id P).toHom = DeltaLogStructure.Hom.id P.toDeltaLogStructure :=
  (rfl)

@[simp]
theorem id_ringHom (P : PrelogPrism p α) : (Hom.id P).ringHom = RingHom.id A :=
  DeltaLogStructure.Hom.id_ringHom _

@[simp]
theorem id_monoidHom (P : PrelogPrism p α) : (Hom.id P).monoidHom = MonoidHom.id M :=
  DeltaLogStructure.Hom.id_monoidHom _

/-- The composite of two maps of prelog prisms. -/
def comp (g : Hom Q R) (f : Hom P Q) : Hom P R where
  toHom := g.toHom.comp f.toHom
  map_ideal_le := by
    rw [DeltaLogStructure.Hom.comp_ringHom, ← Ideal.map_map]
    exact (Ideal.map_mono f.map_ideal_le).trans g.map_ideal_le

theorem comp_toHom (g : Hom Q R) (f : Hom P Q) : (g.comp f).toHom = g.toHom.comp f.toHom :=
  (rfl)

@[simp]
theorem comp_ringHom (g : Hom Q R) (f : Hom P Q) :
    (g.comp f).ringHom = g.ringHom.comp f.ringHom :=
  DeltaLogStructure.Hom.comp_ringHom _ _

@[simp]
theorem comp_monoidHom (g : Hom Q R) (f : Hom P Q) :
    (g.comp f).monoidHom = g.monoidHom.comp f.monoidHom :=
  DeltaLogStructure.Hom.comp_monoidHom _ _

/-- The identity is a left unit for composition. -/
@[simp]
theorem id_comp (f : Hom P Q) : (Hom.id Q).comp f = f := by
  ext <;> simp

/-- The identity is a right unit for composition. -/
@[simp]
theorem comp_id (f : Hom P Q) : f.comp (Hom.id P) = f := by
  ext <;> simp

/-- Composition of maps of prelog prisms is associative. -/
theorem comp_assoc (h : Hom R S) (g : Hom Q R) (f : Hom P Q) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  ext <;> simp [RingHom.comp_assoc, MonoidHom.comp_assoc]

/-- The map of prisms underlying the identity is the identity. -/
@[simp]
theorem toPrismHom_id (P : PrelogPrism p α) : (Hom.id P).toPrismHom = Prism.Hom.id P.toPrism :=
  Prism.Hom.ext (by simp)

/-- The map of prisms underlying a composite is the composite. -/
@[simp]
theorem toPrismHom_comp (g : Hom Q R) (f : Hom P Q) :
    (g.comp f).toPrismHom = g.toPrismHom.comp f.toPrismHom :=
  Prism.Hom.ext (by simp)

end Hom

end Maps

section TrivialMonoid

/-- Over a trivial monoid, prelog prisms are prisms: the only `δ_log`-structure is the rank-one
one (Koshikawa, after Definition 3.3). -/
def prismEquivOfSubsingleton [Subsingleton M] : PrelogPrism p α ≃ Prism p A where
  toFun P := P.toPrism
  invFun P := ⟨default, P⟩
  left_inv P := by
    obtain ⟨D, P⟩ := P
    obtain rfl : default = D := Subsingleton.elim _ _
    rfl
  right_inv _ := rfl

@[simp]
theorem prismEquivOfSubsingleton_apply [Subsingleton M] (P : PrelogPrism p α) :
    prismEquivOfSubsingleton P = P.toPrism :=
  (rfl)

@[simp]
theorem toPrism_prismEquivOfSubsingleton_symm_apply [Subsingleton M] (P : Prism p A) :
    (prismEquivOfSubsingleton.symm P : PrelogPrism p α).toPrism = P :=
  (rfl)

end TrivialMonoid

section RankOne

variable (P : Prism p A)

/-- The **rank-one prelog prism** of a prism `(A, I)` and a prelog structure `α` on which `δ`
vanishes, with `δ_log = 0` (Koshikawa, Example 3.4). -/
def ofDeltaEqZero (h : ∀ m, delta p (α m) = 0) : PrelogPrism p α where
  toDeltaLogStructure := .ofDeltaEqZero h
  toPrism := P

@[simp]
theorem toPrism_ofDeltaEqZero (h : ∀ m, delta p (α m) = 0) : (ofDeltaEqZero P h).toPrism = P :=
  (rfl)

@[simp]
theorem toDeltaLogStructure_ofDeltaEqZero (h : ∀ m, delta p (α m) = 0) :
    (ofDeltaEqZero P h).toDeltaLogStructure = .ofDeltaEqZero h :=
  (rfl)

theorem isRankOne_ofDeltaEqZero (h : ∀ m, delta p (α m) = 0) :
    (ofDeltaEqZero P h).IsRankOne :=
  DeltaLogStructure.isRankOne_ofDeltaEqZero h

/-- The **zero chart** on a prism `(A, I)`: the rank-one prelog prism `(A, I, ℕ → A)` with
`1 ↦ 0` (Koshikawa, Example 3.4). The monoid `ℕ` is written multiplicatively, and `n ↦ 0 ^ n`. -/
def zeroChart : PrelogPrism p (powersHom A (0 : A)) :=
  ofDeltaEqZero P fun n ↦ delta_pow_eq_zero delta_zero n.toAdd

@[simp]
theorem toPrism_zeroChart : (zeroChart P).toPrism = P :=
  (rfl)

@[simp]
theorem deltaLog_zeroChart (n : Multiplicative ℕ) : (zeroChart P).deltaLog n = 0 :=
  DeltaLogStructure.deltaLog_ofDeltaEqZero _ n

theorem isRankOne_zeroChart : (zeroChart P).IsRankOne :=
  isRankOne_ofDeltaEqZero P _

/-- A map of prisms induces a map of their zero charts, the identity on `ℕ`. -/
def Hom.zeroChart {P : Prism p A} {Q : Prism p B} (f : Prism.Hom P Q) :
    Hom (zeroChart P) (zeroChart Q) where
  ringHom := f.toRingHom
  monoidHom := MonoidHom.id _
  map_delta := f.map_delta
  apply_monoidHom n := by simp
  deltaLog_monoidHom _ := by simp
  map_ideal_le := by simp

@[simp]
theorem Hom.zeroChart_ringHom {P : Prism p A} {Q : Prism p B} (f : Prism.Hom P Q) :
    (Hom.zeroChart f).ringHom = f.toRingHom :=
  (rfl)

@[simp]
theorem Hom.zeroChart_monoidHom {P : Prism p A} {Q : Prism p B} (f : Prism.Hom P Q) :
    (Hom.zeroChart f).monoidHom = MonoidHom.id _ :=
  (rfl)

@[simp]
theorem Hom.zeroChart_id (P : Prism p A) :
    Hom.zeroChart (Prism.Hom.id P) = Hom.id (PrelogPrism.zeroChart P) :=
  Hom.ext (by simp) (by simp)

@[simp]
theorem Hom.zeroChart_comp {P : Prism p A} {Q : Prism p B} {R : Prism p C} (g : Prism.Hom Q R)
    (f : Prism.Hom P Q) : Hom.zeroChart (g.comp f) = (Hom.zeroChart g).comp (Hom.zeroChart f) :=
  Hom.ext (by simp) (by simp)

end RankOne

section Units

variable (P : Prism p A)

/-- The **trivial log structure** on a prism `(A, I)`: the prelog prism `(A, I, Aˣ)` with the
inclusion of units as prelog structure and its unique `δ_log`-structure
`δ_log u = δ u * u⁻¹ ^ p` (Koshikawa, Example 3.4). -/
def units : PrelogPrism p (Units.coeHom A) where
  toDeltaLogStructure := .units p A
  toPrism := P

@[simp]
theorem toPrism_units : (units P).toPrism = P :=
  (rfl)

@[simp]
theorem toDeltaLogStructure_units : (units P).toDeltaLogStructure = .units p A :=
  (rfl)

/-- A map of prisms induces a map of their trivial log structures, `Units.map` on units. -/
def Hom.units {P : Prism p A} {Q : Prism p B} (f : Prism.Hom P Q) : Hom (units P) (units Q) where
  ringHom := f.toRingHom
  monoidHom := Units.map f.toRingHom
  map_delta := f.map_delta
  apply_monoidHom _ := by simp
  deltaLog_monoidHom u := by simp [← map_inv]
  map_ideal_le := by simp

@[simp]
theorem Hom.units_ringHom {P : Prism p A} {Q : Prism p B} (f : Prism.Hom P Q) :
    (Hom.units f).ringHom = f.toRingHom :=
  (rfl)

@[simp]
theorem Hom.units_monoidHom {P : Prism p A} {Q : Prism p B} (f : Prism.Hom P Q) :
    (Hom.units f).monoidHom = Units.map f.toRingHom :=
  (rfl)

@[simp]
theorem Hom.units_id (P : Prism p A) :
    Hom.units (Prism.Hom.id P) = Hom.id (PrelogPrism.units P) :=
  Hom.ext (by simp) (by ext; simp)

@[simp]
theorem Hom.units_comp {P : Prism p A} {Q : Prism p B} {R : Prism p C} (g : Prism.Hom Q R)
    (f : Prism.Hom P Q) : Hom.units (g.comp f) = (Hom.units g).comp (Hom.units f) :=
  Hom.ext (by simp) (by ext; simp)

end Units

section BaseChange

variable [Algebra A B] (P : PrelogPrism p α) (hf : IsDeltaMap p (algebraMap A B))
  (hB : IsDerivedComplete (Ideal.span {(p : B)} ⊔ P.ideal.map (algebraMap A B)) B)

/-- The **base change** `(B, I B, M)` of a prelog prism `(A, I, M)` along a `δ`-algebra `B` over
`A` that is derived `(p, I B)`-complete and has no `I`-torsion (Koshikawa, after Example 3.4): the
prelog structure is the composite `M → A → B` and `δ_log` is the composite `M → A → B`. -/
def baseChange (ht : ∀ b : B, (∀ a ∈ P.ideal, algebraMap A B a * b = 0) → b = 0) :
    PrelogPrism p (((algebraMap A B : A →+* B) : A →* B).comp α) where
  toDeltaLogStructure := P.toDeltaLogStructure.map (algebraMap A B) hf.map_delta
  toPrism := P.toPrism.baseChange hf hB ht

@[simp]
theorem toDeltaLogStructure_baseChange
    (ht : ∀ b : B, (∀ a ∈ P.ideal, algebraMap A B a * b = 0) → b = 0) :
    (P.baseChange hf hB ht).toDeltaLogStructure =
      P.toDeltaLogStructure.map (algebraMap A B) hf.map_delta :=
  (rfl)

@[simp]
theorem toPrism_baseChange (ht : ∀ b : B, (∀ a ∈ P.ideal, algebraMap A B a * b = 0) → b = 0) :
    (P.baseChange hf hB ht).toPrism = P.toPrism.baseChange hf hB ht :=
  (rfl)

theorem ideal_baseChange (ht : ∀ b : B, (∀ a ∈ P.ideal, algebraMap A B a * b = 0) → b = 0) :
    (P.baseChange hf hB ht).ideal = P.ideal.map (algebraMap A B) :=
  P.toPrism.baseChange_ideal hf hB ht

/-- The map of prelog prisms `(A, I, M) → (B, I B, M)` to the base change, the identity on `M`. -/
def toBaseChange (ht : ∀ b : B, (∀ a ∈ P.ideal, algebraMap A B a * b = 0) → b = 0) :
    Hom P (P.baseChange hf hB ht) where
  toHom := P.toDeltaLogStructure.toMap (algebraMap A B) hf.map_delta
  map_ideal_le := by simp

@[simp]
theorem toBaseChange_ringHom (ht : ∀ b : B, (∀ a ∈ P.ideal, algebraMap A B a * b = 0) → b = 0) :
    (P.toBaseChange hf hB ht).ringHom = algebraMap A B :=
  DeltaLogStructure.toMap_ringHom _ _ _

@[simp]
theorem toBaseChange_monoidHom
    (ht : ∀ b : B, (∀ a ∈ P.ideal, algebraMap A B a * b = 0) → b = 0) :
    (P.toBaseChange hf hB ht).monoidHom = MonoidHom.id M :=
  DeltaLogStructure.toMap_monoidHom _ _ _

include hB in
/-- **Base-change criterion for prelog prisms** (Koshikawa, after Example 3.4; Bhatt and
Scholze, Lemma 3.5). Let `(A, I, M)` be a prelog prism and `B` a `δ`-algebra over `A` that is
derived `(p, I B)`-complete. Then `(B, I B, M)`, with the composite prelog structure and `δ_log`,
is a prelog prism exactly when `B` has no `I`-torsion. -/
theorem exists_ideal_eq_map_iff :
    (∃ Q : PrelogPrism p (((algebraMap A B : A →+* B) : A →* B).comp α),
        Q.toDeltaLogStructure = P.toDeltaLogStructure.map (algebraMap A B) hf.map_delta ∧
          Q.ideal = P.ideal.map (algebraMap A B)) ↔
      ∀ b : B, (∀ a ∈ P.ideal, algebraMap A B a * b = 0) → b = 0 := by
  refine ⟨fun ⟨Q, _, hQ⟩ ↦ ?_, fun ht ↦ ⟨P.baseChange hf hB ht, rfl, P.ideal_baseChange hf hB ht⟩⟩
  exact (P.toPrism.exists_ideal_eq_map_iff hf hB).mp ⟨Q.toPrism, hQ⟩

end BaseChange

end PrelogPrism

end TauCeti
