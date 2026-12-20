import LeanChecker

/- Optional verification driver. Replay just KZ.olean against its imported environment.
   This file is never imported by KZ.lean. -/
unsafe def verifyKZ : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  replayFromImports `KZ
  IO.println "LeanChecker.replayFromImports KZ completed."

#eval verifyKZ
