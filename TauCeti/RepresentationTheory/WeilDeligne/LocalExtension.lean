/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Transfer
public import TauCeti.RepresentationTheory.WeilDeligne.Induction.Basic
public import TauCeti.RepresentationTheory.WeilDeligne.Local

/-!
# Restriction and induction of local Weil–Deligne parameters along a finite extension

Let `L/K` be a finite extension of nonarchimedean local fields, embedded in a separable closure of
`K` by `ι`, with residue degree `f = f(L/K)`. The Weil transfer
`TauCeti.ClassFieldTheory.weilTransfer K L ι : W_L →* W_K` is an open embedding of index `[L : K]`
with `deg_K ∘ weilTransfer = f · deg_L`, and the residue fields have `q_L = q_K ^ f` elements
(`TauCeti.natCard_residueField`). So the restriction and the finite-index induction of raw
Weil–Deligne parameters along an abstract homomorphism (`TauCeti.WeilDeligneParameter.restrict`,
`TauCeti.WeilDeligneParameter.ind`) specialize to the local parameters of `K` and `L`:

* `TauCeti.LocalWeilDeligneParameter.restrict ι`: a parameter `(V, r, N)` of `K` restricts to the
  parameter `(V, r ∘ weilTransfer, N)` of `L`;
* `TauCeti.LocalWeilDeligneParameter.ind ι`: over a field `E` in which `q_K` is invertible (for
  instance of characteristic zero), a parameter `(V', r', N')` of `L` induces the parameter of `K`
  on the coinduced representation, with `(N F)(w) = q_K ^ deg w • N' (F w)`.

Frobenius reciprocity `TauCeti.LocalWeilDeligneParameter.restrictIndHomEquiv` identifies
morphisms from the restriction of `D` to `D'` with morphisms from `D` to the induction of `D'`.

The raw constructions produce parameters with Frobenius scaling `q_K ^ f`, while the local
parameters of `L` have scaling `q_L`. The transport `TauCeti.WeilDeligneParameter.castQ` along an
equality of scalings keeps the action and the monodromy and changes only the type.

## Main definitions

* `TauCeti.WeilDeligneParameter.castQ`: transport of a raw parameter along `q = q'`.
* `TauCeti.LocalWeilDeligneParameter.restrict`, `TauCeti.LocalWeilDeligneParameter.ind`:
  restriction and induction along the Weil transfer of `L/K`.
* `TauCeti.LocalWeilDeligneParameter.restrictIndHomEquiv`: Frobenius reciprocity.

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in *Modular functions
  of one variable II*, Lecture Notes in Math. 349 (1973), §8.4.1, p. 568.
-/

public section

noncomputable section

open _root_.ValuativeRel

namespace TauCeti

namespace WeilDeligneParameter

variable {E W V V' : Type*} [Field E] [Group W] [TopologicalSpace W] [AddCommGroup V]
  [Module E V] [AddCommGroup V'] [Module E V'] {deg : W →* Multiplicative ℤ} {q q' : ℕ}

/-- The **transport of a raw Weil–Deligne parameter** along an equality `q = q'` of Frobenius
scalings: the same action and monodromy, as a parameter for `q'`. -/
@[expose]
def castQ (h : q = q') (D : WeilDeligneParameter E W V deg q) :
    WeilDeligneParameter E W V deg q' where
  r := D.r
  isOpen_ker := D.isOpen_ker
  N := D.N
  isNilpotent_N := D.isNilpotent_N
  conj_N w := h ▸ D.conj_N w

@[simp]
theorem castQ_r (h : q = q') (D : WeilDeligneParameter E W V deg q) : (D.castQ h).r = D.r :=
  (rfl)

@[simp]
theorem castQ_N (h : q = q') (D : WeilDeligneParameter E W V deg q) : (D.castQ h).N = D.N :=
  (rfl)

@[simp]
theorem castQ_rfl (D : WeilDeligneParameter E W V deg q) : D.castQ rfl = D :=
  (rfl)

/-- Morphisms out of a transported parameter are morphisms into the transport of the target the
other way: both are linear maps intertwining the same actions and monodromies. -/
def homCastQEquiv (h : q = q') (D : WeilDeligneParameter E W V deg q)
    (D' : WeilDeligneParameter E W V' deg q') : Hom (D.castQ h) D' ≃ Hom D (D'.castQ h.symm) where
  toFun φ := ⟨φ.toIntertwiningMap, φ.comp_N⟩
  invFun φ := ⟨φ.toIntertwiningMap, φ.comp_N⟩

@[simp]
theorem homCastQEquiv_apply_apply (h : q = q') (D : WeilDeligneParameter E W V deg q)
    (D' : WeilDeligneParameter E W V' deg q') (φ : Hom (D.castQ h) D') (v : V) :
    homCastQEquiv h D D' φ v = φ v :=
  (rfl)

@[simp]
theorem homCastQEquiv_symm_apply_apply (h : q = q') (D : WeilDeligneParameter E W V deg q)
    (D' : WeilDeligneParameter E W V' deg q') (φ : Hom D (D'.castQ h.symm)) (v : V) :
    (homCastQEquiv h D D').symm φ v = φ v :=
  (rfl)

end WeilDeligneParameter

namespace LocalWeilDeligneParameter

open ClassFieldTheory

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
  (ι : L →ₐ[K] SeparableClosure K) {E V V' : Type*} [Field E] [AddCommGroup V] [Module E V]
  [AddCommGroup V'] [Module E V']

/-- The degree relation along the Weil transfer in additive form:
`deg_K (weilTransfer w) = f(L/K) · deg_L w`. -/
theorem toAdd_weilDegree_weilTransfer (w : WeilGroup L) :
    (weilDegree K (weilTransfer K L ι w)).toAdd = inertiaDegree K L * (weilDegree L w).toAdd := by
  rw [weilDegree_weilTransfer, toAdd_pow, nsmul_eq_mul]

/-- The **restriction** of a local Weil–Deligne parameter of `K` to the finite extension `L`
embedded by `ι`: the parameter `(V, r ∘ weilTransfer, N)` of `L`. -/
def restrict (D : LocalWeilDeligneParameter K E V) : LocalWeilDeligneParameter L E V :=
  (WeilDeligneParameter.restrict (weilTransfer K L ι) (continuous_weilTransfer K L ι)
    (inertiaDegree K L) (toAdd_weilDegree_weilTransfer ι) D).castQ
      (natCard_residueField K L).symm

@[simp]
theorem restrict_r_apply (D : LocalWeilDeligneParameter K E V) (w : WeilGroup L) :
    (restrict ι D).r w = D.r (weilTransfer K L ι w) := by
  simp [restrict]

@[simp]
theorem restrict_N (D : LocalWeilDeligneParameter K E V) : (restrict ι D).N = D.N := by
  simp [restrict]

/-- The residue field of a nonarchimedean local field has a nonzero number of elements in a
field of characteristic zero. -/
theorem natCard_residueField_ne_zero [CharZero E] : (Nat.card 𝓀[K] : E) ≠ 0 :=
  Nat.cast_ne_zero.2 Nat.card_pos.ne'

/-- The **induction** of a local Weil–Deligne parameter `(V', r', N')` of the finite extension `L`
embedded by `ι` to `K`, given that `q_K` is invertible in `E`: the coinduced representation along
the Weil transfer, with monodromy `(N F)(w) = q_K ^ deg w • N' (F w)`. -/
def ind (hq : (Nat.card 𝓀[K] : E) ≠ 0) (D' : LocalWeilDeligneParameter L E V') :
    LocalWeilDeligneParameter K E (Representation.coindV (weilTransfer K L ι) D'.r) :=
  WeilDeligneParameter.ind (weilTransfer K L ι) (inertiaDegree K L)
    (toAdd_weilDegree_weilTransfer ι) hq (isOpenMap_weilTransfer K L ι)
    (D'.castQ (natCard_residueField K L))

@[simp]
theorem ind_r (hq : (Nat.card 𝓀[K] : E) ≠ 0) (D' : LocalWeilDeligneParameter L E V') :
    (ind ι hq D').r = Representation.coind (weilTransfer K L ι) D'.r :=
  WeilDeligneParameter.ind_r _

@[simp]
theorem ind_N (hq : (Nat.card 𝓀[K] : E) ≠ 0) (D' : LocalWeilDeligneParameter L E V') :
    (ind ι hq D').N = WeilDeligneParameter.indN (weilTransfer K L ι) (inertiaDegree K L)
      (toAdd_weilDegree_weilTransfer ι) hq (D'.castQ (natCard_residueField K L)) :=
  WeilDeligneParameter.ind_N _

/-- **Frobenius reciprocity for local Weil–Deligne parameters** along a finite extension `L/K`:
morphisms from the restriction of `D` to `L` into `D'` correspond to morphisms from `D` into the
induction of `D'` to `K`. -/
def restrictIndHomEquiv (hq : (Nat.card 𝓀[K] : E) ≠ 0) (D : LocalWeilDeligneParameter K E V)
    (D' : LocalWeilDeligneParameter L E V') :
    WeilDeligneParameter.Hom (restrict ι D) D' ≃ WeilDeligneParameter.Hom D (ind ι hq D') :=
  (WeilDeligneParameter.homCastQEquiv _ _ D').trans
    (WeilDeligneParameter.restrictIndHomEquiv (isOpenMap_weilTransfer K L ι)
      (continuous_weilTransfer K L ι) D _)

/-- Frobenius reciprocity sends `φ` to `v ↦ (w ↦ φ (r(w) v))`. -/
theorem restrictIndHomEquiv_apply_apply_val (hq : (Nat.card 𝓀[K] : E) ≠ 0)
    (D : LocalWeilDeligneParameter K E V) (D' : LocalWeilDeligneParameter L E V')
    (φ : WeilDeligneParameter.Hom (restrict ι D) D') (v : V) (w : WeilGroup K) :
    (restrictIndHomEquiv ι hq D D' φ v).val w = φ (D.r w v) := by
  have h := WeilDeligneParameter.restrictIndHomEquiv_apply (hq := hq)
    (isOpenMap_weilTransfer K L ι) (continuous_weilTransfer K L ι) D
    (D'.castQ (natCard_residueField K L))
    (WeilDeligneParameter.homCastQEquiv (natCard_residueField K L).symm _ D' φ)
  exact (congrArg (fun Ψ ↦ (Ψ v).val w) h).trans
    (WeilDeligneParameter.Hom.toInd_apply_val _ _ _ _ _)

/-- The inverse of Frobenius reciprocity evaluates at `1`: `Ψ ↦ (v ↦ (Ψ v)(1))`. -/
theorem restrictIndHomEquiv_symm_apply_apply (hq : (Nat.card 𝓀[K] : E) ≠ 0)
    (D : LocalWeilDeligneParameter K E V) (D' : LocalWeilDeligneParameter L E V')
    (Ψ : WeilDeligneParameter.Hom D (ind ι hq D')) (v : V) :
    (restrictIndHomEquiv ι hq D D').symm Ψ v = (Ψ v).val 1 := by
  have h := WeilDeligneParameter.restrictIndHomEquiv_symm_apply
    (isOpenMap_weilTransfer K L ι) (continuous_weilTransfer K L ι) D
    (D'.castQ (natCard_residueField K L)) Ψ
  exact (congrArg (fun φ ↦ φ v) h).trans (WeilDeligneParameter.Hom.ofInd_apply _ _ _ _)

end LocalWeilDeligneParameter

end TauCeti
