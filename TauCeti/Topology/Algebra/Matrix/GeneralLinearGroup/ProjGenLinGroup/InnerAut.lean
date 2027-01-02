/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ProjGenLinGroup
import TauCeti.Data.Matrix.Basis
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.InnerAut

/-!
# The conjugation representation of `PGL(n, R)` is a topological embedding

An element of `PGL(n, R)` acts on the matrix algebra `Mₙ(R)` by conjugation
(`Matrix.ProjGenLinGroup.innerAut`). If `R` is a commutative topological ring with open units, for
example a topological field, then the quotient topology of `GL n R` on `PGL(n, R)` is the topology
of pointwise convergence on `Mₙ(R)`. So two usual topologies on `PGL(n, R)` agree: the quotient
topology, and the topology as a group of algebra automorphisms of `Mₙ(R)`.

The proof recovers `h` near `1` from its conjugation. For a fixed index `q`, the matrix with entries
`(h E_{iq} h⁻¹)_{pq} = h_{pi} (h⁻¹)_{qq}` is the multiple of `h` by the scalar `(h⁻¹)_{qq}`, which
is a unit near `h = 1`.

## Main results

* `Matrix.ProjGenLinGroup.continuous_innerAut`: over a topological commutative ring, conjugation is
  continuous on `PGL(n, R)`.
* `Matrix.ProjGenLinGroup.isEmbedding_innerAut`: over a commutative topological ring with open
  units, conjugation is a topological embedding of `PGL(n, R)` in the space of maps from `Mₙ(R)` to
  itself.
-/

public section

open Filter Topology
open scoped MatrixGroups

namespace Matrix.ProjGenLinGroup

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [TopologicalSpace R]

/-- Conjugation by elements of `PGL(n, R)` is continuous, as a map to the space of maps of the
matrix algebra with the topology of pointwise convergence. -/
theorem continuous_innerAut [IsTopologicalSemiring R] :
    Continuous fun g : PGL(n, R) ↦ ⇑(innerAut g) :=
  isQuotientMap_mk.continuous_iff.2 <| by
    simpa only [Function.comp_def, innerAut_mk] using GeneralLinearGroup.continuous_innerAut

/-- The class in `PGL(n, R)` of an invertible matrix extends to a function on all matrices that is
continuous at every invertible matrix. -/
private theorem exists_continuousAt_eq_mk [IsTopologicalRing R] [IsOpenUnits R] :
    ∃ c : Matrix n n R → PGL(n, R), ∀ h : GL n R, ContinuousAt c h ∧ c h = mk h := by
  classical
  let c (M : Matrix n n R) : PGL(n, R) := if h : IsUnit M then mk h.unit else 1
  have hc (h : GL n R) : c h = mk h := by simp [c]
  exact ⟨c, fun h ↦ ⟨IsOpenUnits.isOpenEmbedding_unitsVal.continuousAt_iff.1
    (continuous_mk.congr fun g ↦ (hc g).symm).continuousAt, hc h⟩⟩

omit [TopologicalSpace R] in
/-- If a multiple `z • M` of a nonempty matrix is invertible, then `z` is a unit. -/
private theorem isUnit_of_isUnit_smul [Nonempty n] {z : R} {M : Matrix n n R}
    (h : IsUnit (z • M)) : IsUnit z := by
  obtain ⟨q⟩ := ‹Nonempty n›
  obtain ⟨N, hN⟩ := h.exists_right_inv
  exact .of_mul_eq_one ((M * N) q q) (by simpa using congr_fun₂ hN q q)

/-- **The conjugation representation of `PGL(n, R)` is a topological embedding** over a
commutative topological ring `R` with open units, for example over a topological field: a net in
`PGL(n, R)` converges if its conjugates of every matrix converge. -/
theorem isEmbedding_innerAut [IsTopologicalRing R] [IsOpenUnits R] :
    IsEmbedding fun g : PGL(n, R) ↦ ⇑(innerAut g) := by
  refine ⟨isInducing_iff_nhds.2 fun g ↦ le_antisymm
    continuous_innerAut.continuousAt.tendsto.le_comap ?_,
    DFunLike.coe_injective.comp innerAut_injective⟩
  obtain ⟨g, rfl⟩ := mk_surjective g
  cases isEmpty_or_nonempty n
  · have : Subsingleton PGL(n, R) := mk_surjective.subsingleton
    exact fun s hs ↦ univ_mem' fun x ↦ Subsingleton.elim (mk g) x ▸ mem_of_mem_nhds hs
  obtain ⟨q⟩ := ‹Nonempty n›
  -- If `f` is the conjugation by `g * h`, then `s f` is the multiple of `h` by `(h⁻¹) q q`.
  let s (f : Matrix n n R → Matrix n n R) : Matrix n n R :=
    .of fun p i ↦ (GeneralLinearGroup.innerAut g⁻¹ (f (single i q 1))) p q
  have hs (h : GL n R) : s (innerAut (mk (g * h))) = (h⁻¹ : GL n R) q q • (h : Matrix n n R) := by
    ext p i
    simp only [s, of_apply, innerAut_mk]
    rw [map_mul, AlgEquiv.mul_apply, GeneralLinearGroup.innerAut_inv_apply_innerAut,
      GeneralLinearGroup.innerAut_apply, mul_single_mul_apply]
    simp [mul_comm]
  have hcont : Continuous s := continuous_matrix fun p i ↦
    (((continuous_const.matrix_mul (continuous_apply (single i q 1))).matrix_mul
      continuous_const).matrix_elem p q).congr fun f ↦
        congr_fun₂ (GeneralLinearGroup.innerAut_apply g⁻¹ (f (single i q 1))).symm p q
  obtain ⟨c, hc⟩ := exists_continuousAt_eq_mk (n := n) (R := R)
  have hinv (g' : PGL(n, R)) (h : IsUnit (s (innerAut g'))) :
      mk g * c (s (innerAut g')) = g' := by
    obtain ⟨h', rfl⟩ : ∃ h', mk (g * h') = g' := by
      obtain ⟨g', rfl⟩ := mk_surjective g'
      exact ⟨g⁻¹ * g', by rw [mul_inv_cancel_left]⟩
    rw [hs] at h ⊢
    have hz := isUnit_of_isUnit_smul h
    have h'' : (h'⁻¹ : GL n R) q q • (h' : Matrix n n R) =
        (h' * .scalar n hz.unit : GL n R) := by
      ext; simp [mul_comm]
    rw [h'', (hc _).2, map_mul mk h', mk_scalar hz.unit, mul_one, map_mul]
  have hone : s (innerAut (mk g)) = (1 : GL n R) := by simpa using hs 1
  have hcs : ContinuousAt (fun f ↦ mk g * c (s f)) (innerAut (mk g)) :=
    .mul continuousAt_const <|
      ContinuousAt.comp (g := c) (f := s) (hone ▸ (hc 1).1) hcont.continuousAt
  have hev : ∀ᶠ g' in comap (fun g : PGL(n, R) ↦ ⇑(innerAut g)) (𝓝 (innerAut (mk g))),
      mk g * c (s (innerAut g')) = g' :=
    ((hcont.continuousAt.eventually_mem
      (IsOpenUnits.isOpenEmbedding_unitsVal.isOpen_range.mem_nhds ⟨1, hone.symm⟩)).comap _).mono
      hinv
  have h := (hcs.tendsto.comp tendsto_comap).congr' hev
  rw [hinv _ (hone ▸ Units.isUnit _)] at h
  exact tendsto_id'.1 h

end Matrix.ProjGenLinGroup
