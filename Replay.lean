module
import LeanChecker

/- Optional verification driver. Replay just Solution.olean against its imported environment.
   This file is never imported by Solution.lean. -/
unsafe def verifyKZ : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  replayFromImports `Solution
  IO.println "LeanChecker.replayFromImports Solution completed."

#eval verifyKZ
