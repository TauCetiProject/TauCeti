/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.DeRham
import TauCeti.LinearAlgebra.LinearMap.Range

/-!
# The graded Higgs field of a Griffiths-transversal connection

Let `c : ModuleConnection d M` be a connection on an `A`-module `M`, and let
`F : ℤ → Submodule A M` be a descending filtration satisfying Griffiths transversality
(`c.IsGriffithsTransversal F`): `c m ∈ range ((F (i - 1)).subtype.rTensor Ω)` for all `m ∈ F i`.

Although `c` itself is only `R`-linear, the Leibniz correction `m ⊗ₜ d a` for `m` in a submodule `N`
lies in `range (N.subtype.rTensor Ω)`. Passing to the quotient by this range therefore gives an
**`A`-linear** map `c.secondFundamentalForm N` from `N` to
`(M ⊗[A] Ω) ⧸ range (N.subtype.rTensor Ω)`, the **second fundamental form** of `N`, which
vanishes if and only if `N` is horizontal.

For `N = F i`, Griffiths transversality at `i + 1` shows that it also kills `F (i + 1)`. It
therefore induces the graded Higgs component `c.grHiggs hc i` from `F i ⧸ F (i + 1)` to
`(M ⊗[A] Ω) ⧸ range ((F i).subtype.rTensor Ω)`, sending `[m]` to `[c m]`
(`TauCeti.ModuleConnection.grHiggs`). Griffiths transversality at `i` shows that its values lie in
the image of `F (i - 1) ⊗ Ω` (`TauCeti.ModuleConnection.range_grHiggs_le`), so that the graded Higgs
field has degree `-1`.

This yields Katz's horizontality criterion (Katz, Corollary 1.4.1.9): the `i`-th step `F i` is
horizontal (`∀ m ∈ F i, c m ∈ range ((F i).subtype.rTensor Ω)`) iff `c.grHiggs hc i = 0`
(`TauCeti.ModuleConnection.grHiggs_eq_zero_iff`).

## Main definitions

* `TauCeti.ModuleConnection.secondFundamentalForm`: the `A`-linear map `m ↦ [c m]` on a submodule.
* `TauCeti.ModuleConnection.grHiggs`: the `A`-linear graded Higgs map induced by a
  Griffiths-transversal connection.
* `TauCeti.ModuleConnection.grHiggsCodRestrict`: the graded Higgs map with codomain restricted to
  the image of the preceding filtration step.

## Main results

* `TauCeti.ModuleConnection.secondFundamentalForm_eq_zero_iff`: a submodule is horizontal if and
  only if its second fundamental form vanishes.
* `TauCeti.ModuleConnection.grHiggs_mk`: `c.grHiggs hc i [m] = [c m]`.
* `TauCeti.ModuleConnection.range_grHiggs_le`: `c.grHiggs hc i` takes values in the image of
  `F (i - 1) ⊗ Ω`.
* `TauCeti.ModuleConnection.grHiggs_eq_zero_iff`: `F i` is horizontal if and only if
  `c.grHiggs hc i = 0`.

The graded Higgs square commutes exactly when the defect of horizontality on the
given filtration step vanishes modulo that step in the target
(`TauCeti.ModuleConnection.grHiggs_naturality_iff`).

## References

* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), Proposition 1.4.1.7 and Corollary 1.4.1.9.
-/

public section

open scoped TensorProduct

namespace TauCeti.ModuleConnection

variable {R A Ω M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup Ω] [Module A Ω] [Module R Ω]
  [AddCommGroup M] [Module A M] {d : Derivation R A Ω}

/-- The **second fundamental form** of a submodule `N` of a module with connection: the `A`-linear
map `N →ₗ[A] (M ⊗[A] Ω) ⧸ range (N.subtype.rTensor Ω)` sending `m` to `[c m]`. The Leibniz term
`m ⊗ₜ d a` lies in `range (N.subtype.rTensor Ω)` and vanishes in the quotient. -/
def secondFundamentalForm (c : ModuleConnection d M) (N : Submodule A M) :
    N →ₗ[A] (M ⊗[A] Ω) ⧸ LinearMap.range (N.subtype.rTensor Ω) where
  toFun m := Submodule.Quotient.mk (c m.val)
  map_add' m n := by simp only [Submodule.coe_add, map_add, Submodule.Quotient.mk_add]
  map_smul' a m := by
    simp only [SetLike.val_smul, leibniz, Submodule.Quotient.mk_add, RingHom.id_apply,
      Submodule.Quotient.mk_smul]
    have hmem : m.val ⊗ₜ[A] d a ∈ LinearMap.range (N.subtype.rTensor Ω) :=
      ⟨m ⊗ₜ[A] d a, by rw [LinearMap.rTensor_tmul, Submodule.subtype_apply]⟩
    rw [(Submodule.Quotient.mk_eq_zero _).mpr hmem, add_zero]

/-- The second fundamental form of `N` sends `m` to the class of `c m`. -/
@[simp]
theorem secondFundamentalForm_apply (c : ModuleConnection d M) (N : Submodule A M) (m : N) :
    c.secondFundamentalForm N m = Submodule.Quotient.mk (c m.val) := by
  simp only [secondFundamentalForm, LinearMap.coe_mk, AddHom.coe_mk]

/-- The second fundamental form of `N` vanishes if and only if `N` is horizontal for `c`. -/
theorem secondFundamentalForm_eq_zero_iff (c : ModuleConnection d M) (N : Submodule A M) :
    c.secondFundamentalForm N = 0 ↔ ∀ m ∈ N, c m ∈ LinearMap.range (N.subtype.rTensor Ω) := by
  simp only [LinearMap.ext_iff, secondFundamentalForm_apply, LinearMap.zero_apply,
    Submodule.Quotient.mk_eq_zero, Subtype.forall]

/-- **The graded Higgs component** `gr^i_F ∇` of a Griffiths-transversal connection `c`, as an
`A`-linear map from `F i / (F i ∩ F (i + 1))` to `(M ⊗[A] Ω) ⧸ range ((F i).subtype.rTensor Ω)`. For
a descending filtration the source is `F i / F (i + 1)`. -/
def grHiggs (c : ModuleConnection d M) {F : ℤ → Submodule A M}
    (hc : c.IsGriffithsTransversal F) (i : ℤ) :
    (F i ⧸ (F (i + 1)).comap (F i).subtype) →ₗ[A]
      (M ⊗[A] Ω) ⧸ LinearMap.range ((F i).subtype.rTensor Ω) :=
  ((F (i + 1)).comap (F i).subtype).liftQ (c.secondFundamentalForm (F i)) fun m hm ↦ by
    rw [LinearMap.mem_ker, secondFundamentalForm_apply, Submodule.Quotient.mk_eq_zero]
    have hgt := (isGriffithsTransversal_iff c F).mp hc (i + 1) m.val hm
    rwa [add_sub_cancel_right] at hgt

/-- Evaluating `c.grHiggs hc i` on the class of `m ∈ F i` gives the class of `c m`. -/
@[simp]
theorem grHiggs_mk (c : ModuleConnection d M) {F : ℤ → Submodule A M}
    (hc : c.IsGriffithsTransversal F) (i : ℤ) (m : F i) :
    c.grHiggs hc i (Submodule.Quotient.mk m) = Submodule.Quotient.mk (c m.val) := by
  simp only [grHiggs, Submodule.liftQ_apply, secondFundamentalForm_apply]

/-- The graded Higgs component `c.grHiggs hc i` takes values in the image of `F (i - 1) ⊗ Ω`. -/
theorem range_grHiggs_le (c : ModuleConnection d M) {F : ℤ → Submodule A M}
    (hc : c.IsGriffithsTransversal F) (i : ℤ) :
    LinearMap.range (c.grHiggs hc i) ≤
      (LinearMap.range ((F (i - 1)).subtype.rTensor Ω)).map
        (LinearMap.range ((F i).subtype.rTensor Ω)).mkQ := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [grHiggs_mk, ← Submodule.mkQ_apply]
  exact Submodule.mem_map_of_mem ((isGriffithsTransversal_iff c F).mp hc i m.val m.property)

/-- The graded Higgs component as a map into the image of `F (i - 1) ⊗ Ω` in
`(M ⊗[A] Ω) ⧸ range ((F i).subtype.rTensor Ω)`: the Higgs field lowers the filtration degree by
one. -/
def grHiggsCodRestrict (c : ModuleConnection d M) {F : ℤ → Submodule A M}
    (hc : c.IsGriffithsTransversal F) (i : ℤ) :
    (F i ⧸ (F (i + 1)).comap (F i).subtype) →ₗ[A]
      (LinearMap.range ((F (i - 1)).subtype.rTensor Ω)).map
        (LinearMap.range ((F i).subtype.rTensor Ω)).mkQ :=
  (c.grHiggs hc i).codRestrict _ fun x ↦ c.range_grHiggs_le hc i (LinearMap.mem_range_self _ x)

/-- `c.grHiggsCodRestrict hc i` has the same values as `c.grHiggs hc i`. -/
@[simp]
theorem coe_grHiggsCodRestrict_apply (c : ModuleConnection d M) {F : ℤ → Submodule A M}
    (hc : c.IsGriffithsTransversal F) (i : ℤ) (x : F i ⧸ (F (i + 1)).comap (F i).subtype) :
    (c.grHiggsCodRestrict hc i x : (M ⊗[A] Ω) ⧸ LinearMap.range ((F i).subtype.rTensor Ω)) =
      c.grHiggs hc i x := by
  rw [grHiggsCodRestrict, LinearMap.codRestrict_apply]

/-- **Katz's horizontality criterion** (Katz, Corollary 1.4.1.9). For a Griffiths-transversal
filtration `F`, the graded Higgs component `c.grHiggs hc i` vanishes if and only if `F i` is
horizontal for `c`. -/
theorem grHiggs_eq_zero_iff (c : ModuleConnection d M) {F : ℤ → Submodule A M}
    (hc : c.IsGriffithsTransversal F) (i : ℤ) :
    c.grHiggs hc i = 0 ↔ ∀ m ∈ F i, c m ∈ LinearMap.range ((F i).subtype.rTensor Ω) := by
  simp only [LinearMap.ext_iff, Submodule.Quotient.forall, grHiggs_mk, LinearMap.zero_apply,
    Submodule.Quotient.mk_eq_zero, Subtype.forall]

/-- A filtered map intertwines the graded Higgs components exactly when the defect of
horizontality preserves the filtration at this step. In particular horizontal filtered
maps induce maps of the graded Higgs fields. -/
theorem grHiggs_naturality_iff {N : Type*} [AddCommGroup N] [Module A N]
    (c : ModuleConnection d M) (c' : ModuleConnection d N)
    {F : ℤ → Submodule A M} {G : ℤ → Submodule A N}
    (hc : c.IsGriffithsTransversal F) (hc' : c'.IsGriffithsTransversal G)
    (f : M →ₗ[A] N) (i : ℤ) (hi : ∀ x ∈ F i, f x ∈ G i)
    (hs : ∀ x ∈ F (i + 1), f x ∈ G (i + 1)) :
    let g := ((F (i + 1)).comap (F i).subtype).mapQ ((G (i + 1)).comap (G i).subtype)
      (f.restrict hi)
      (fun x hx ↦ Submodule.mem_comap.mpr (hs x (Submodule.mem_comap.mp hx)))
    let t := (LinearMap.range ((F i).subtype.rTensor Ω)).mapQ
      (LinearMap.range ((G i).subtype.rTensor Ω)) (f.rTensor Ω) (by
        apply LinearMap.range_le_comap_range_of_comp_eq (f := (f.restrict hi).rTensor Ω)
        have h : (G i).subtype ∘ₗ f.restrict hi = f ∘ₗ (F i).subtype :=
          LinearMap.subtype_comp_restrict hi
        simpa only [LinearMap.rTensor_comp] using congrArg (LinearMap.rTensor Ω) h.symm)
    (c'.grHiggs hc' i).comp g = t.comp (c.grHiggs hc i) ↔
      ∀ x ∈ F i, c' (f x) - f.rTensor Ω (c x) ∈ LinearMap.range ((G i).subtype.rTensor Ω) := by
  intro g t
  rw [LinearMap.ext_iff, (Submodule.Quotient.mk_surjective _).forall]
  rw [Subtype.forall]
  refine forall_congr' fun a ↦ forall_congr' fun ha ↦ ?_
  dsimp only [g, t, LinearMap.comp_apply]
  erw [Submodule.mapQ_apply, grHiggs_mk, grHiggs_mk, Submodule.mapQ_apply,
    Submodule.Quotient.eq, LinearMap.coe_restrict_apply]

end TauCeti.ModuleConnection
