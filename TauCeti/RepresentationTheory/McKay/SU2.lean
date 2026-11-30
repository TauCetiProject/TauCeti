/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.McKay.Basic
public import TauCeti.RepresentationTheory.SU2.Standard

/-!
# The McKay correspondence for finite subgroups of `SU(2)`

Specializing `FDRep.exists_isMcKayLabeling` to `TauCeti.SU2.stdFDRep H` yields
`TauCeti.SU2.exists_isMcKayLabeling` for nontrivial finite `H ≤ SU(2)`, and
`TauCeti.SU2.stdFDRepConjIso` transports labelings between conjugate subgroups.
-/

public section

open CategoryTheory

namespace TauCeti.SU2

/-- **The McKay correspondence for finite nontrivial subgroups of `SU(2)`.** -/
theorem exists_isMcKayLabeling (H : Subgroup SU2) [Finite H] [Nontrivial H] :
    ∃ (t : AffineDynkinType) (e : SimpleClasses (FDRep ℂ H) ≃ Fin t.nodes),
      t.Valid ∧ FDRep.IsMcKayLabeling (stdFDRep H) t e :=
  (stdFDRep H).exists_isMcKayLabeling (finrank_stdFDRep H) (stdFDRep_ρ_injective H)
    (det_stdFDRep_ρ H)

/-- Conjugation by `g : SU2` preserves McKay labelings of the standard representation between
conjugate subgroups `H` and `K = H.map (MulAut.conj g : SU2 →* SU2)`. -/
theorem isMcKayLabeling_conj_iff {H K : Subgroup SU2} {g : SU2}
    (hK : K = H.map (MulAut.conj g : SU2 →* SU2)) (t : AffineDynkinType)
    (e : SimpleClasses (FDRep ℂ K) ≃ Fin t.nodes) :
    FDRep.IsMcKayLabeling (stdFDRep H) t
        ((SimpleClasses.equiv (Action.resEquiv (FGModuleCat ℂ)
            (((MulAut.conj g).subgroupMap H).trans
              (MulEquiv.subgroupCongr hK.symm)))).symm.trans e) ↔
      FDRep.IsMcKayLabeling (stdFDRep K) t e := by
  rw [← FDRep.isMcKayLabeling_congr (stdFDRepConjIso hK) t, FDRep.isMcKayLabeling_res_iff]

/-- Transport a McKay labeling of `TauCeti.SU2.stdFDRep K` to a conjugate subgroup `H` with
`K = H.map (MulAut.conj g : SU2 →* SU2)`. -/
theorem isMcKayLabeling_conj {H K : Subgroup SU2} {g : SU2}
    (hK : K = H.map (MulAut.conj g : SU2 →* SU2)) {t : AffineDynkinType}
    {e : SimpleClasses (FDRep ℂ K) ≃ Fin t.nodes} (h : FDRep.IsMcKayLabeling (stdFDRep K) t e) :
    FDRep.IsMcKayLabeling (stdFDRep H) t
      ((SimpleClasses.equiv (Action.resEquiv (FGModuleCat ℂ)
          (((MulAut.conj g).subgroupMap H).trans
            (MulEquiv.subgroupCongr hK.symm)))).symm.trans e) :=
  h.of_mulEquiv _ (stdFDRepConjIso hK)

end TauCeti.SU2
