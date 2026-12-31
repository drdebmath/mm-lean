module

public import MobilityMatters.Formalization.Claims.Gathering.AsyncWeak
public import MobilityMatters.Formalization.Claims.Gathering.NoMultiplicity
public import MobilityMatters.Formalization.Claims.Gathering.TwoSsync
public import MobilityMatters.Formalization.Claims.Gathering.Homonymous
public import MobilityMatters.Formalization.Claims.Gathering.Crash
public import MobilityMatters.Formalization.Claims.Gathering.CrashAsyncRestricted
public import MobilityMatters.Formalization.Claims.Gathering.CrashOneAxisOpaque
public import MobilityMatters.Formalization.Claims.Gathering.ByzantineSsync
public import MobilityMatters.Formalization.Claims.Gathering.Fsync
public import MobilityMatters.Formalization.Claims.Gathering.ByzantineFsync
public import MobilityMatters.Formalization.Claims.Gathering.ByzantineRoundRobin
public import MobilityMatters.Formalization.Claims.Gathering.LimitedCompass
public import MobilityMatters.Formalization.Claims.Gathering.LimitedCompassRigid
public import MobilityMatters.Formalization.Claims.Gathering.LimitedOneAxis
public import MobilityMatters.Formalization.Claims.Gathering.LimitedFsync
public import MobilityMatters.Formalization.Claims.Gathering.TwoLights
public import MobilityMatters.Formalization.Claims.Gathering.TwoFcomSsync
public import MobilityMatters.Formalization.Claims.Gathering.TwoFcom
public import MobilityMatters.Formalization.Claims.Gathering.TwoFcomRigid
public import MobilityMatters.Formalization.Claims.Gathering.TwoFsta
public import MobilityMatters.Formalization.Claims.Gathering.TwoFstaRigid
public import MobilityMatters.Formalization.Claims.Gathering.TwoFstaAsync
public import MobilityMatters.Formalization.Claims.Gathering.TwoLightsCrash
public import MobilityMatters.Formalization.Claims.Gathering.TwoLightsMobility
public import MobilityMatters.Formalization.Claims.Gathering.LightsMobilityOpaque
public import MobilityMatters.Formalization.Claims.Gathering.LightsSsync
public import MobilityMatters.Formalization.Claims.Gathering.LightsAsync
public import MobilityMatters.Formalization.Claims.Gathering.LightsSsyncSelfstab
public import MobilityMatters.Formalization.Claims.Gathering.FcomSsync
public import MobilityMatters.Formalization.Claims.Gathering.FstaSsync
public import MobilityMatters.Formalization.Claims.Gathering.FcomSequential
public import MobilityMatters.Formalization.Claims.Gathering.FatFew
public import MobilityMatters.Formalization.Claims.Gathering.Fat
public import MobilityMatters.Formalization.Claims.Gathering.FatTransparent
public import MobilityMatters.Formalization.Claims.Gathering.DefectedFsync
public import MobilityMatters.Formalization.Claims.Gathering.DefectedFsyncNonRigid
public import MobilityMatters.Formalization.Claims.Gathering.DefectedDistanceFsync
public import MobilityMatters.Formalization.Claims.Gathering.DefectedDistanceSsync
public import MobilityMatters.Formalization.Claims.Gathering.DefectedAdversarialOneAxis

@[expose] public section

/-!
# The obligations of the survey's claims: the family `gathering`

GENERATED FILE, by `scripts/formalize.py`.  Since 12 Nov 2026 the claims of the
family are one file per variant, `Formalization/Claims/Gathering/<Variant>.lean`; this
file imports them all.  The umbrella `MobilityMatters/Formalization/Claims.lean`
imports the files of all the families.
-/
