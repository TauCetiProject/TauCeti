/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Filtration.Basic
public import TauCeti.RepresentationTheory.WeilDeligne.Operations

import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# Subobjects, quotients and graded pieces of Weil–Deligne parameters

Let `D = (V, r, N)` be a raw Weil–Deligne parameter (`TauCeti.WeilDeligneParameter`) of a
topological group `W`, and `p` a subspace of `V` stable under the Weil action `r` and the monodromy
`N`. Then `r` and `N` restrict to `p` and descend to `V ⧸ p`, giving the subobject
`TauCeti.WeilDeligneParameter.subrepresentation` and the quotient
`TauCeti.WeilDeligneParameter.quotient`. For an increasing filtration
`Fil : ℤ → Submodule E V` by stable subspaces, the graded pieces
`Fil i ⧸ Fil (i - 1)` (`TauCeti.GradedPiece`) are parameters as well
(`TauCeti.WeilDeligneParameter.gradedPiece`), on which `r(w)` and `N` act by the induced maps
`TauCeti.GradedPiece.map`.

The example to have in mind is the restriction to a decomposition group of a global Galois
representation with a weight filtration: the filtration is stable under the local Weil group and
its monodromy, and its graded pieces are the local parameters of the pure constituents.

## Main definitions

* `TauCeti.WeilDeligneParameter.subrepresentation`, with the inclusion
  `TauCeti.WeilDeligneParameter.Hom.subtype`; a morphism with values in the subspace factors
  uniquely through it (`TauCeti.WeilDeligneParameter.Hom.codRestrict`).
* `TauCeti.WeilDeligneParameter.quotient`, with the projection
  `TauCeti.WeilDeligneParameter.Hom.mkQ`; a morphism vanishing on the subspace factors uniquely
  through it (`TauCeti.WeilDeligneParameter.Hom.liftQ`).
* `TauCeti.WeilDeligneParameter.gradedPiece`: the graded pieces of a stable filtration, with the
  projection `TauCeti.WeilDeligneParameter.Hom.toGradedPiece` from the step of the filtration; a
  morphism from that step vanishing on the previous one factors uniquely through it
  (`TauCeti.WeilDeligneParameter.Hom.liftGradedPiece`). Filtered morphisms and isomorphisms induce
  `TauCeti.WeilDeligneParameter.Hom.gradedPieceMap` and
  `TauCeti.WeilDeligneParameter.Iso.gradedPieceCongr`.
* `TauCeti.WeilDeligneParameter.gradedPieceIsoOfEqBotOfEqTop`: a filtration that jumps from `0` to
  `V` at the step `i` has graded piece `D` in degree `i`.

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in *Modular functions
  of one variable II*, Lecture Notes in Math. 349 (1973), §8.4.
-/

public section

noncomputable section

namespace TauCeti.WeilDeligneParameter

variable {E W V V' : Type*} [Field E] [Group W] [TopologicalSpace W] [SeparatelyContinuousMul W]
  [AddCommGroup V] [Module E V] [AddCommGroup V'] [Module E V'] {deg : W →* Multiplicative ℤ}
  {q : ℕ}

/-! ### Subobjects -/

section Sub

variable (D : WeilDeligneParameter E W V deg q) (p : Submodule E V)
  (hr : ∀ w, p ≤ p.comap (D.r w)) (hN : p ≤ p.comap D.N)

/-- The restriction of a Weil–Deligne parameter to a subspace stable under the Weil action and the
monodromy. -/
def subrepresentation : WeilDeligneParameter E W p deg q where
  r := D.r.subrepresentation p hr
  isOpen_ker := Subgroup.isOpen_mono (fun w hw ↦ MonoidHom.mem_ker.2 <| LinearMap.ext fun x ↦
    Subtype.ext <| by simp [MonoidHom.mem_ker.1 hw]) D.isOpen_ker
  N := D.N.restrict hN
  isNilpotent_N := Module.End.isNilpotent.restrict hN D.isNilpotent_N
  conj_N w := LinearMap.ext fun x ↦ Subtype.ext <| by simpa using D.r_apply_N_apply_r_inv_apply w x

@[simp]
theorem subrepresentation_r : (D.subrepresentation p hr hN).r = D.r.subrepresentation p hr :=
  (rfl)

@[simp]
theorem subrepresentation_N : (D.subrepresentation p hr hN).N = D.N.restrict hN :=
  (rfl)

/-- The inclusion of a stable subspace, as a morphism of parameters. -/
def Hom.subtype : Hom (D.subrepresentation p hr hN) D where
  toLinearMap := p.subtype
  isIntertwining' _ := LinearMap.ext fun _ ↦ by simp
  comp_N := LinearMap.ext fun _ ↦ by simp

@[simp]
theorem Hom.subtype_toLinearMap : (Hom.subtype D p hr hN).toLinearMap = p.subtype :=
  (rfl)

@[simp]
theorem Hom.subtype_apply (x : p) : Hom.subtype D p hr hN x = x :=
  (rfl)

variable {D} {D' : WeilDeligneParameter E W V' deg q}

/-- A morphism of parameters with values in a stable subspace, as a morphism to that subspace. -/
def Hom.codRestrict (f : Hom D' D) (h : ∀ x, f x ∈ p) : Hom D' (D.subrepresentation p hr hN) where
  toLinearMap := f.toLinearMap.codRestrict p h
  isIntertwining' w := LinearMap.ext fun x ↦ Subtype.ext <| by simpa using f.map_r_apply w x
  comp_N := LinearMap.ext fun x ↦ Subtype.ext <| by simpa using f.map_N_apply x

@[simp]
theorem Hom.codRestrict_toLinearMap (f : Hom D' D) (h : ∀ x, f x ∈ p) :
    (f.codRestrict p hr hN h).toLinearMap = f.toLinearMap.codRestrict p h :=
  (rfl)

@[simp]
theorem Hom.coe_codRestrict_apply (f : Hom D' D) (h : ∀ x, f x ∈ p) (x : V') :
    (f.codRestrict p hr hN h x : V) = f x :=
  (rfl)

@[simp]
theorem Hom.subtype_comp_codRestrict (f : Hom D' D) (h : ∀ x, f x ∈ p) :
    (Hom.subtype D p hr hN).comp (f.codRestrict p hr hN h) = f :=
  Hom.ext (LinearMap.ext fun x ↦ by simp)

/-- The factorization of a morphism of parameters through a stable subspace is unique. -/
theorem Hom.codRestrict_unique (f : Hom D' D) (h : ∀ x, f x ∈ p)
    (g : Hom D' (D.subrepresentation p hr hN)) (hg : (Hom.subtype D p hr hN).comp g = f) :
    g = f.codRestrict p hr hN h :=
  Hom.ext (LinearMap.ext fun x ↦ Subtype.ext <| by simp [← hg])

end Sub

/-! ### Quotients -/

section Quotient

variable (D : WeilDeligneParameter E W V deg q) (p : Submodule E V)
  (hr : ∀ w, p ≤ p.comap (D.r w)) (hN : p ≤ p.comap D.N)

/-- The quotient of a Weil–Deligne parameter by a subspace stable under the Weil action and the
monodromy. -/
def quotient : WeilDeligneParameter E W (V ⧸ p) deg q where
  r := D.r.quotient p hr
  isOpen_ker := Subgroup.isOpen_mono (fun w hw ↦ MonoidHom.mem_ker.2 <|
    Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦ by simp [MonoidHom.mem_ker.1 hw])
    D.isOpen_ker
  N := p.mapQ p D.N hN
  isNilpotent_N := Module.End.IsNilpotent.mapQ hN D.isNilpotent_N
  conj_N w := Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦ by
    simpa using congrArg p.mkQ (D.r_apply_N_apply_r_inv_apply w x)

@[simp]
theorem quotient_r : (D.quotient p hr hN).r = D.r.quotient p hr :=
  (rfl)

@[simp]
theorem quotient_N : (D.quotient p hr hN).N = p.mapQ p D.N hN :=
  (rfl)

/-- The projection onto the quotient by a stable subspace, as a morphism of parameters. -/
def Hom.mkQ : Hom D (D.quotient p hr hN) where
  toLinearMap := p.mkQ
  isIntertwining' _ := LinearMap.ext fun _ ↦ by simp
  comp_N := LinearMap.ext fun _ ↦ by simp

@[simp]
theorem Hom.mkQ_toLinearMap : (Hom.mkQ D p hr hN).toLinearMap = p.mkQ :=
  (rfl)

@[simp]
theorem Hom.mkQ_apply (x : V) : Hom.mkQ D p hr hN x = Submodule.Quotient.mk x :=
  (rfl)

variable {D} {D' : WeilDeligneParameter E W V' deg q}

/-- The morphism of parameters that a morphism vanishing on a stable subspace induces on the
quotient. -/
def Hom.liftQ (f : Hom D D') (h : ∀ x ∈ p, f x = 0) : Hom (D.quotient p hr hN) D' where
  toLinearMap := p.liftQ f.toLinearMap fun x hx ↦ LinearMap.mem_ker.2 (h x hx)
  isIntertwining' w := Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦ by
    simpa using f.map_r_apply w x
  comp_N := Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦ by simpa using f.map_N_apply x

@[simp]
theorem Hom.liftQ_toLinearMap (f : Hom D D') (h : ∀ x ∈ p, f x = 0) :
    (f.liftQ p hr hN h).toLinearMap =
      p.liftQ f.toLinearMap fun x hx ↦ LinearMap.mem_ker.2 (h x hx) :=
  (rfl)

@[simp]
theorem Hom.liftQ_mk (f : Hom D D') (h : ∀ x ∈ p, f x = 0) (x : V) :
    f.liftQ p hr hN h (Submodule.Quotient.mk x) = f x :=
  (rfl)

@[simp]
theorem Hom.liftQ_comp_mkQ (f : Hom D D') (h : ∀ x ∈ p, f x = 0) :
    (f.liftQ p hr hN h).comp (Hom.mkQ D p hr hN) = f :=
  Hom.ext (LinearMap.ext fun x ↦ by simp)

/-- The factorization of a morphism of parameters through the quotient by a stable subspace is
unique. -/
theorem Hom.liftQ_unique (f : Hom D D') (h : ∀ x ∈ p, f x = 0) (g : Hom (D.quotient p hr hN) D')
    (hg : g.comp (Hom.mkQ D p hr hN) = f) : g = f.liftQ p hr hN h :=
  Hom.ext (Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦ by simp [← hg])

end Quotient

/-! ### Graded pieces -/

section GradedPiece

variable (D : WeilDeligneParameter E W V deg q) (Fil : ℤ → Submodule E V)
  (hr : ∀ w i, Fil i ≤ (Fil i).comap (D.r w)) (hN : ∀ i, Fil i ≤ (Fil i).comap D.N) (i : ℤ)

/-- The graded piece `Fil i ⧸ Fil (i - 1)` of a Weil–Deligne parameter along a filtration by
subspaces stable under the Weil action and the monodromy. -/
def gradedPiece : WeilDeligneParameter E W (GradedPiece Fil i) deg q :=
  (D.subrepresentation (Fil i) (fun w ↦ hr w i) (hN i)).quotient
    ((Fil (i - 1)).comap (Fil i).subtype) (fun w _ hx ↦ hr w (i - 1) hx) (fun _ hx ↦ hN (i - 1) hx)

/-- The projection of the step `Fil i` of a stable filtration onto the graded piece of degree `i`,
as a morphism of parameters. -/
def Hom.toGradedPiece : Hom (D.subrepresentation (Fil i) (fun w ↦ hr w i) (hN i))
    (D.gradedPiece Fil hr hN i) :=
  Hom.mkQ _ _ _ _

@[simp]
theorem Hom.toGradedPiece_toLinearMap : (Hom.toGradedPiece D Fil hr hN i).toLinearMap =
    ((Fil (i - 1)).comap (Fil i).subtype).mkQ :=
  (rfl)

/-- The projection onto the graded piece sends a vector to its class. -/
@[simp]
theorem Hom.toGradedPiece_apply (x : Fil i) :
    Hom.toGradedPiece D Fil hr hN i x = Submodule.Quotient.mk x :=
  (rfl)

/-- The Weil group acts on a graded piece by the induced maps. -/
@[simp]
theorem gradedPiece_r_apply (w : W) :
    (D.gradedPiece Fil hr hN i).r w = GradedPiece.map (D.r w) (hr w) i :=
  Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦ by
    simpa [LinearMap.restrict_apply] using
      ((Hom.toGradedPiece D Fil hr hN i).map_r_apply w x).symm

/-- The monodromy of a graded piece is the induced map. -/
@[simp]
theorem gradedPiece_N : (D.gradedPiece Fil hr hN i).N = GradedPiece.map D.N hN i :=
  Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦ by
    simpa [LinearMap.restrict_apply] using
      ((Hom.toGradedPiece D Fil hr hN i).map_N_apply x).symm

section Lift

variable {D Fil hr hN i} {D' : WeilDeligneParameter E W V' deg q}

/-- The morphism of parameters that a morphism from the step `Fil i` vanishing on `Fil (i - 1)`
induces on the graded piece of degree `i`. -/
def Hom.liftGradedPiece (f : Hom (D.subrepresentation (Fil i) (fun w ↦ hr w i) (hN i)) D')
    (h : ∀ x : Fil i, (x : V) ∈ Fil (i - 1) → f x = 0) : Hom (D.gradedPiece Fil hr hN i) D' :=
  f.liftQ _ _ _ h

@[simp]
theorem Hom.liftGradedPiece_toLinearMap
    (f : Hom (D.subrepresentation (Fil i) (fun w ↦ hr w i) (hN i)) D')
    (h : ∀ x : Fil i, (x : V) ∈ Fil (i - 1) → f x = 0) :
    (f.liftGradedPiece h).toLinearMap = ((Fil (i - 1)).comap (Fil i).subtype).liftQ f.toLinearMap
      fun x hx ↦ LinearMap.mem_ker.2 (h x hx) :=
  (rfl)

@[simp]
theorem Hom.liftGradedPiece_mk
    (f : Hom (D.subrepresentation (Fil i) (fun w ↦ hr w i) (hN i)) D')
    (h : ∀ x : Fil i, (x : V) ∈ Fil (i - 1) → f x = 0) (x : Fil i) :
    f.liftGradedPiece h (Submodule.Quotient.mk x) = f x :=
  Hom.liftQ_mk _ _ _ f h x

@[simp]
theorem Hom.liftGradedPiece_comp_toGradedPiece
    (f : Hom (D.subrepresentation (Fil i) (fun w ↦ hr w i) (hN i)) D')
    (h : ∀ x : Fil i, (x : V) ∈ Fil (i - 1) → f x = 0) :
    (f.liftGradedPiece h).comp (Hom.toGradedPiece D Fil hr hN i) = f :=
  Hom.liftQ_comp_mkQ _ _ _ f h

/-- The factorization of a morphism of parameters through the graded piece is unique. -/
theorem Hom.liftGradedPiece_unique
    (f : Hom (D.subrepresentation (Fil i) (fun w ↦ hr w i) (hN i)) D')
    (h : ∀ x : Fil i, (x : V) ∈ Fil (i - 1) → f x = 0) (g : Hom (D.gradedPiece Fil hr hN i) D')
    (hg : g.comp (Hom.toGradedPiece D Fil hr hN i) = f) : g = f.liftGradedPiece h :=
  Hom.liftQ_unique _ _ _ f h g hg

end Lift

section Map

variable {D Fil hr hN} {V'' : Type*} [AddCommGroup V''] [Module E V'']
  {D' : WeilDeligneParameter E W V' deg q} {Fil' : ℤ → Submodule E V'}
  {hr' : ∀ w i, Fil' i ≤ (Fil' i).comap (D'.r w)} {hN' : ∀ i, Fil' i ≤ (Fil' i).comap D'.N}
  {D'' : WeilDeligneParameter E W V'' deg q} {Fil'' : ℤ → Submodule E V''}
  {hr'' : ∀ w i, Fil'' i ≤ (Fil'' i).comap (D''.r w)}
  {hN'' : ∀ i, Fil'' i ≤ (Fil'' i).comap D''.N}

/-- The morphism of graded pieces induced by a filtered morphism of parameters. -/
def Hom.gradedPieceMap (f : Hom D D') (hf : ∀ i, Fil i ≤ (Fil' i).comap f.toLinearMap) (i : ℤ) :
    Hom (D.gradedPiece Fil hr hN i) (D'.gradedPiece Fil' hr' hN' i) where
  toLinearMap := GradedPiece.map f.toLinearMap hf i
  isIntertwining' w := Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦ by
    simp [f.map_r_apply]
  comp_N := Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦ by simp [f.map_N_apply]

@[simp]
theorem Hom.gradedPieceMap_toLinearMap (f : Hom D D')
    (hf : ∀ i, Fil i ≤ (Fil' i).comap f.toLinearMap) :
    (f.gradedPieceMap (hr := hr) (hN := hN) (hr' := hr') (hN' := hN') hf i).toLinearMap =
      GradedPiece.map f.toLinearMap hf i :=
  (rfl)

@[simp]
theorem Hom.gradedPieceMap_mk (f : Hom D D') (hf : ∀ i, Fil i ≤ (Fil' i).comap f.toLinearMap)
    (x : Fil i) : f.gradedPieceMap (hr := hr) (hN := hN) (hr' := hr') (hN' := hN') hf i
      (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨f x, hf i x.property⟩ :=
  GradedPiece.map_mk f.toLinearMap hf i x

@[simp]
theorem Hom.gradedPieceMap_id
    (h : ∀ i, Fil i ≤ (Fil i).comap (Hom.id D).toLinearMap := fun _ ↦ by simp) :
    (Hom.id D).gradedPieceMap h i = Hom.id (D.gradedPiece Fil hr hN i) :=
  Hom.ext (Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦ by simp)

/-- The morphism of graded pieces induced by a composite is the composite of the induced
morphisms. -/
theorem Hom.gradedPieceMap_comp (g : Hom D' D'') (f : Hom D D')
    (hg : ∀ i, Fil' i ≤ (Fil'' i).comap g.toLinearMap)
    (hf : ∀ i, Fil i ≤ (Fil' i).comap f.toLinearMap)
    (hgf : ∀ i, Fil i ≤ (Fil'' i).comap (g.comp f).toLinearMap :=
      fun i ↦ by
        rw [Hom.comp_toLinearMap]
        exact (hf i).trans (Submodule.comap_mono (hg i))) :
    (g.comp f).gradedPieceMap (hr := hr) (hN := hN) (hr' := hr'') (hN' := hN'') hgf i =
      (g.gradedPieceMap (hr := hr') (hN := hN') hg i).comp (f.gradedPieceMap hf i) :=
  Hom.ext (Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦ by simp)

/-- An isomorphism of parameters carrying one filtration to the other induces isomorphisms of the
graded pieces. -/
def Iso.gradedPieceCongr (f : Iso D D')
    (hf : ∀ i, (Fil i).map (f.toLinearEquiv : V →ₗ[E] V') = Fil' i) (i : ℤ) :
    Iso (D.gradedPiece Fil hr hN i) (D'.gradedPiece Fil' hr' hN' i) where
  toLinearEquiv := GradedPiece.congr f.toLinearEquiv hf i
  isIntertwining' w := Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦ by
    simp [f.map_r_apply]
  comp_N := Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦ by simp [f.map_N_apply]

@[simp]
theorem Iso.gradedPieceCongr_toLinearEquiv (f : Iso D D')
    (hf : ∀ i, (Fil i).map (f.toLinearEquiv : V →ₗ[E] V') = Fil' i) :
    (f.gradedPieceCongr (hr := hr) (hN := hN) (hr' := hr') (hN' := hN') hf i).toLinearEquiv =
      GradedPiece.congr f.toLinearEquiv hf i :=
  (rfl)

@[simp]
theorem Iso.gradedPieceCongr_mk (f : Iso D D')
    (hf : ∀ i, (Fil i).map (f.toLinearEquiv : V →ₗ[E] V') = Fil' i) (x : Fil i) :
    f.gradedPieceCongr (hr := hr) (hN := hN) (hr' := hr') (hN' := hN') hf i
      (Submodule.Quotient.mk x) =
        Submodule.Quotient.mk ⟨f x, hf i ▸ Submodule.mem_map_of_mem x.property⟩ :=
  GradedPiece.congr_mk f.toLinearEquiv hf i x

@[simp]
theorem Iso.toHom_gradedPieceCongr (f : Iso D D')
    (hf : ∀ i, (Fil i).map (f.toLinearEquiv : V →ₗ[E] V') = Fil' i) :
    (f.gradedPieceCongr (hr := hr) (hN := hN) (hr' := hr') (hN' := hN') hf i).toHom =
      f.toHom.gradedPieceMap (fun i ↦ by
        rw [Iso.toHom_toLinearMap]
        exact Submodule.map_le_iff_le_comap.1 (hf i).le) i :=
  Hom.ext (Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦ by simp)

@[simp]
theorem Iso.gradedPieceCongr_refl
    (h : ∀ i, (Fil i).map ((Iso.refl D).toLinearEquiv : V →ₗ[E] V) = Fil i :=
      fun _ ↦ by rw [Iso.refl_toLinearEquiv]; exact Submodule.map_id _) :
    (Iso.refl D).gradedPieceCongr h i = Iso.refl (D.gradedPiece Fil hr hN i) :=
  Iso.ext (LinearEquiv.toLinearMap_injective <|
    Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦ by simp)

/-- The isomorphism of graded pieces induced by a composite is the composite of the induced
isomorphisms. -/
theorem Iso.gradedPieceCongr_trans (f : Iso D D') (g : Iso D' D'')
    (hf : ∀ i, (Fil i).map (f.toLinearEquiv : V →ₗ[E] V') = Fil' i)
    (hg : ∀ i, (Fil' i).map (g.toLinearEquiv : V' →ₗ[E] V'') = Fil'' i)
    (hfg : ∀ i, (Fil i).map ((f.trans g).toLinearEquiv : V →ₗ[E] V'') = Fil'' i := fun i ↦ by
      rw [Iso.trans_toLinearEquiv, LinearEquiv.coe_trans, Submodule.map_comp, hf, hg]) :
    (f.trans g).gradedPieceCongr (hr := hr) (hN := hN) (hr' := hr'') (hN' := hN'') hfg i =
      (f.gradedPieceCongr (hr' := hr') (hN' := hN') hf i).trans (g.gradedPieceCongr hg i) :=
  Iso.ext (LinearEquiv.toLinearMap_injective <|
    Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦ by simp)

@[simp]
theorem Iso.gradedPieceCongr_symm (f : Iso D D')
    (hf : ∀ i, (Fil i).map (f.toLinearEquiv : V →ₗ[E] V') = Fil' i) :
    (f.gradedPieceCongr (hr := hr) (hN := hN) (hr' := hr') (hN' := hN') hf i).symm =
      f.symm.gradedPieceCongr (fun i ↦ by
        rw [Iso.symm_toLinearEquiv, Submodule.map_symm_eq_iff, hf]) i :=
  Iso.ext <| by
    simp only [Iso.symm_toLinearEquiv, Iso.gradedPieceCongr_toLinearEquiv, GradedPiece.congr_symm]

end Map

variable {Fil i}

/-- If a stable filtration jumps from `0` to `V` at the step `i`, the graded piece of degree `i` of
a parameter `D` on `V` is `D` itself. -/
def gradedPieceIsoOfEqBotOfEqTop (h₀ : Fil (i - 1) = ⊥) (h₁ : Fil i = ⊤) :
    Iso D (D.gradedPiece Fil hr hN i) where
  toLinearEquiv := (Submodule.Subquotient.equivOfEqBotOfEqTop h₀ h₁).symm
  isIntertwining' w := LinearMap.ext fun v ↦ by simp
  comp_N := LinearMap.ext fun v ↦ by simp

@[simp]
theorem gradedPieceIsoOfEqBotOfEqTop_toLinearEquiv (h₀ : Fil (i - 1) = ⊥) (h₁ : Fil i = ⊤) :
    (D.gradedPieceIsoOfEqBotOfEqTop hr hN h₀ h₁).toLinearEquiv =
      (Submodule.Subquotient.equivOfEqBotOfEqTop h₀ h₁).symm :=
  (rfl)

/-- The isomorphism `gradedPieceIsoOfEqBotOfEqTop` sends a vector to its class. -/
@[simp]
theorem gradedPieceIsoOfEqBotOfEqTop_apply (h₀ : Fil (i - 1) = ⊥) (h₁ : Fil i = ⊤) (v : V) :
    D.gradedPieceIsoOfEqBotOfEqTop hr hN h₀ h₁ v =
      Submodule.Quotient.mk ⟨v, h₁ ▸ Submodule.mem_top⟩ :=
  Submodule.Subquotient.equivOfEqBotOfEqTop_symm_apply h₀ h₁ v

end GradedPiece

end TauCeti.WeilDeligneParameter
