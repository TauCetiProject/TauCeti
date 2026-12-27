/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.QInteger
public import TauCeti.RingTheory.WittVector.Big.Divisors

import TauCeti.Algebra.Group.Basic

/-!
# q-FV-systems

Let `R` be a commutative ring and write `W_m(R)` for the big Witt ring of the truncation set of
divisors of `m`. A *q-FV-system* over `R` is a family of commutative rings `E_m` with elements
`q ∈ E_m` such that `q ^ m = 1`, ring homomorphisms `W_m(R) → E_m`, and for `d ∣ m` a ring
homomorphism `F_{m/d} : E_m → E_d` and an additive map `V_{m/d} : E_d → E_m`. The maps `F` and `V`
are `ℤ[q]`-linear and compatible with the Frobenius and Verschiebung of big Witt vectors, and
satisfy

`F_{m/d} V_{m/d} = m / d` and `V_{m/d} F_{m/d} = [m/d]_{q ^ d}`,

where `[n]_x = 1 + x + ⋯ + x ^ (n - 1)`. The second relation deforms the relation
`V_n F_n = V_n(1)` of big Witt vectors: `V_{m/d}(1)` becomes the polynomial `[m/d]_{q ^ d}` in `q`.

An element `q` of a ring is the same as a `ℤ[q]`-algebra structure on it, and a ring homomorphism
`W_m(R) → E_m` together with `q ^ m = 1` is the same as a `ℤ[q]`-algebra homomorphism
`W_m(R)[q]/(q ^ m - 1) → E_m`. We use the first form of these data.

Transitivity of `F` and `V` along `e ∣ d ∣ m` is not part of the definition.

The indices `m` range over a truncation set `S`, a set of positive integers closed under divisors.
For `S = ⊤` these are all positive integers.

## Main definitions

* `TauCeti.QFVSystem S R E`: the structure of a q-FV-system over `R` on the family of rings `E`,
  indexed by `S`.
* `TauCeti.QFVSystem.Hom Φ Φ'`: morphisms of q-FV-systems.
* `TauCeti.QFVSystem.restrict`: restriction to a smaller truncation set.
* `TauCeti.QFVSystem.comap`: restriction along a homomorphism of coefficient rings.

## References

* F. Wagner, *q-Witt vectors and q-Hodge complexes*, arXiv:2410.23078v5, §2.2, Definition 2.8.
-/

public section

noncomputable section

namespace TauCeti

open BigWitt TruncationSet QCrys

variable {S T : TruncationSet} {R R' : Type*} [CommRing R] [CommRing R']

/-- A **q-FV-system** over `R`, on a family of commutative rings `E m` indexed by a truncation
set `S`. -/
@[ext]
structure QFVSystem (S : TruncationSet) (R : Type*) [CommRing R] (E : S → Type*)
    [∀ m, CommRing (E m)] where
  /-- The structure map `W_m(R) → E_m`. -/
  structureMap (m : S) : BigWittVector (divisors m) R →+* E m
  /-- The element `q` of `E_m`. -/
  q (m : S) : E m
  /-- The Frobenius `F_{m/d} : E_m → E_d`. -/
  frobenius {d m : S} (h : (d : ℕ) ∈ divisors m) : E m →+* E d
  /-- The Verschiebung `V_{m/d} : E_d → E_m`. -/
  verschiebung {d m : S} (h : (d : ℕ) ∈ divisors m) : E d →+ E m
  q_pow (m : S) : q m ^ (m : ℕ) = 1
  frobenius_q {d m : S} (h : (d : ℕ) ∈ divisors m) : frobenius h (q m) = q d
  verschiebung_q_mul {d m : S} (h : (d : ℕ) ∈ divisors m) (x : E d) :
    verschiebung h (q d * x) = q m * verschiebung h x
  frobenius_structureMap {d m : S} (h : (d : ℕ) ∈ divisors m)
    (x : BigWittVector (divisors m) R) :
    frobenius h (structureMap m x) = structureMap d (BigWittVector.divisorsFrobenius h x)
  verschiebung_structureMap {d m : S} (h : (d : ℕ) ∈ divisors m)
    (x : BigWittVector (divisors d) R) :
    verschiebung h (structureMap d x) = structureMap m (BigWittVector.divisorsVerschiebung h x)
  frobenius_verschiebung {d m : S} (h : (d : ℕ) ∈ divisors m) (x : E d) :
    frobenius h (verschiebung h x) = (m / d : ℕ) * x
  verschiebung_frobenius {d m : S} (h : (d : ℕ) ∈ divisors m) (x : E m) :
    verschiebung h (frobenius h x) = qInteger (q m ^ (d : ℕ)) (m / d) * x

namespace QFVSystem

variable {E E' E'' : S → Type*} [∀ m, CommRing (E m)] [∀ m, CommRing (E' m)]
  [∀ m, CommRing (E'' m)]

attribute [simp] q_pow frobenius_q verschiebung_q_mul frobenius_structureMap
  verschiebung_structureMap frobenius_verschiebung verschiebung_frobenius

variable (Φ : QFVSystem S R E)

/-- `V_{m/d}(1) = [m/d]_{q ^ d}`. -/
@[simp]
theorem verschiebung_one {d m : S} (h : (d : ℕ) ∈ divisors m) :
    Φ.verschiebung h 1 = qInteger (Φ.q m ^ (d : ℕ)) (m / d) := by
  simpa using Φ.verschiebung_frobenius h 1

/-- `V_{m/d}(q ^ n x) = q ^ n V_{m/d}(x)`. -/
@[simp]
theorem verschiebung_q_pow_mul {d m : S} (h : (d : ℕ) ∈ divisors m) (n : ℕ) (x : E d) :
    Φ.verschiebung h (Φ.q d ^ n * x) = Φ.q m ^ n * Φ.verschiebung h x :=
  apply_pow_mul_eq_pow_mul (Φ.verschiebung_q_mul h) n x

/-- `V_{m/d}([n]_{q ^ k} x) = [n]_{q ^ k} V_{m/d}(x)`. -/
@[simp]
theorem verschiebung_qInteger_mul {d m : S} (h : (d : ℕ) ∈ divisors m) (k n : ℕ) (x : E d) :
    Φ.verschiebung h (qInteger (Φ.q d ^ k) n * x) =
      qInteger (Φ.q m ^ k) n * Φ.verschiebung h x :=
  apply_qInteger_pow_mul _ (Φ.verschiebung_q_mul h) k n x

/-- The image of `V_{m/d}` is killed by `q ^ d - 1`. -/
theorem q_pow_sub_one_mul_verschiebung_eq_zero {d m : S} (h : (d : ℕ) ∈ divisors m) (x : E d) :
    (Φ.q m ^ (d : ℕ) - 1) * Φ.verschiebung h x = 0 := by
  rw [sub_one_mul, ← Φ.verschiebung_q_pow_mul, Φ.q_pow, one_mul, sub_self]

/-- The relation `[d/e]_{q ^ e} V_{m/d}(x) = V_{m/e}(F_{d/e}(x))`, for `x ∈ W_d(R)`, holds in every
q-FV-system. -/
theorem qInteger_mul_structureMap_divisorsVerschiebung {d e m : S} (hd : (d : ℕ) ∈ divisors m)
    (he : (e : ℕ) ∈ divisors d) (x : BigWittVector (divisors d) R) :
    qInteger (Φ.q m ^ (e : ℕ)) (d / e) *
        Φ.structureMap m (BigWittVector.divisorsVerschiebung hd x) =
      Φ.structureMap m (BigWittVector.divisorsVerschiebung (mem_divisors_trans he hd)
        (BigWittVector.divisorsFrobenius he x)) := by
  rw [← BigWittVector.divisorsVerschiebung_divisorsVerschiebung he hd,
    ← Φ.verschiebung_structureMap, ← Φ.verschiebung_structureMap, ← Φ.verschiebung_structureMap,
    ← Φ.frobenius_structureMap, Φ.verschiebung_frobenius, Φ.verschiebung_qInteger_mul]

/-- The restriction of a q-FV-system to a smaller truncation set. -/
@[expose, simps]
def restrict (h : T ≤ S) : QFVSystem T R fun m ↦ E ⟨m, h m.property⟩ where
  structureMap m := Φ.structureMap ⟨m, h m.property⟩
  q m := Φ.q ⟨m, h m.property⟩
  frobenius hd := Φ.frobenius hd
  verschiebung hd := Φ.verschiebung hd
  q_pow _ := Φ.q_pow _
  frobenius_q _ := Φ.frobenius_q _
  verschiebung_q_mul _ := Φ.verschiebung_q_mul _
  frobenius_structureMap {d m} :=
    Φ.frobenius_structureMap (d := ⟨d, h d.property⟩) (m := ⟨m, h m.property⟩)
  verschiebung_structureMap {d m} :=
    Φ.verschiebung_structureMap (d := ⟨d, h d.property⟩) (m := ⟨m, h m.property⟩)
  frobenius_verschiebung _ := Φ.frobenius_verschiebung _
  verschiebung_frobenius _ := Φ.verschiebung_frobenius _

/-- A homomorphism `f : R' → R` makes a q-FV-system over `R` into one over `R'`, with the same
rings, Frobenius and Verschiebung maps. -/
@[expose, simps]
def comap (f : R' →+* R) : QFVSystem S R' E where
  structureMap m := (Φ.structureMap m).comp (BigWittVector.map f)
  q := Φ.q
  frobenius := Φ.frobenius
  verschiebung := Φ.verschiebung
  q_pow := Φ.q_pow
  frobenius_q := Φ.frobenius_q
  verschiebung_q_mul := Φ.verschiebung_q_mul
  frobenius_structureMap h x := by simp
  verschiebung_structureMap h x := by simp
  frobenius_verschiebung := Φ.frobenius_verschiebung
  verschiebung_frobenius := Φ.verschiebung_frobenius

-- The fields of a restriction are those of `Φ`, so the next three equalities hold by definition.
@[simp]
theorem restrict_self : Φ.restrict le_rfl = Φ :=
  rfl

@[simp]
theorem restrict_restrict {U : TruncationSet} (hUT : U ≤ T) (hTS : T ≤ S) :
    (Φ.restrict hTS).restrict hUT = Φ.restrict (hUT.trans hTS) :=
  rfl

@[simp]
theorem restrict_comap (h : T ≤ S) (f : R' →+* R) :
    (Φ.comap f).restrict h = (Φ.restrict h).comap f :=
  rfl

@[simp]
theorem comap_id : Φ.comap (RingHom.id R) = Φ := by
  ext <;> simp

@[simp]
theorem comap_comap {R'' : Type*} [CommRing R''] (f : R' →+* R) (g : R'' →+* R') :
    (Φ.comap f).comap g = Φ.comap (f.comp g) := by
  ext <;> simp [BigWittVector.map_map]

/-- A morphism of q-FV-systems over `R`: a family of ring homomorphisms compatible with the
structure maps, with `q`, and with the Frobenius and Verschiebung maps. -/
@[ext]
structure Hom (Φ : QFVSystem S R E) (Φ' : QFVSystem S R E') where
  /-- The component `E_m → E'_m` of a morphism. -/
  app (m : S) : E m →+* E' m
  app_structureMap (m : S) (x : BigWittVector (divisors m) R) :
    app m (Φ.structureMap m x) = Φ'.structureMap m x
  app_q (m : S) : app m (Φ.q m) = Φ'.q m
  app_frobenius {d m : S} (h : (d : ℕ) ∈ divisors m) (x : E m) :
    app d (Φ.frobenius h x) = Φ'.frobenius h (app m x)
  app_verschiebung {d m : S} (h : (d : ℕ) ∈ divisors m) (x : E d) :
    app m (Φ.verschiebung h x) = Φ'.verschiebung h (app d x)

namespace Hom

attribute [simp] app_structureMap app_q app_frobenius app_verschiebung

variable {Φ} {Φ' : QFVSystem S R E'} {Φ'' : QFVSystem S R E''}

variable (Φ) in
/-- The identity morphism of a q-FV-system. -/
@[expose, simps]
protected def id : Hom Φ Φ where
  app m := RingHom.id (E m)
  app_structureMap _ _ := rfl
  app_q _ := rfl
  app_frobenius _ _ := rfl
  app_verschiebung _ _ := rfl

/-- The composite of two morphisms of q-FV-systems. -/
@[expose, simps]
def comp (g : Hom Φ' Φ'') (f : Hom Φ Φ') : Hom Φ Φ'' where
  app m := (g.app m).comp (f.app m)
  app_structureMap _ _ := by simp
  app_q _ := by simp
  app_frobenius _ _ := by simp
  app_verschiebung _ _ := by simp

@[simp]
theorem id_comp (f : Hom Φ Φ') : (Hom.id Φ').comp f = f :=
  Hom.ext (funext fun _ ↦ RingHom.id_comp _)

@[simp]
theorem comp_id (f : Hom Φ Φ') : f.comp (Hom.id Φ) = f :=
  Hom.ext (funext fun _ ↦ RingHom.comp_id _)

theorem comp_assoc {E''' : S → Type*} [∀ m, CommRing (E''' m)] {Φ''' : QFVSystem S R E'''}
    (h : Hom Φ'' Φ''') (g : Hom Φ' Φ'') (f : Hom Φ Φ') :
    (h.comp g).comp f = h.comp (g.comp f) :=
  Hom.ext (funext fun _ ↦ RingHom.comp_assoc _ _ _)

end Hom

end QFVSystem

end TauCeti
