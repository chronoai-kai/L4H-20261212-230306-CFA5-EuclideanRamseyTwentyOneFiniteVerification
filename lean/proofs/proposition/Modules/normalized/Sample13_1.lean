import NatCertificate

private theorem witnessPoints :
    intSortedPoints (13 * maximumGapScale : ℕ) 21
      (1 * (maximumGapScale / 10) : ℕ) 25607181600 =
      [0, 0, 4423058640, 4423058640, 8380532160, 8380532160, 11872420560, 11872420560, 14898723840, 14898723840, 17459442000, 17459442000, 19554575040, 19554575040, 21184122960, 21184122960, 22348085760, 22348085760, 23046463440, 23046463440, 23279256000] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 13 1 25607181600 = 6983776800 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 13 1 0 6983776800 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 13 1 1 6983776800 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 13 1 2 6983776800 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 13 1 3 6983776800 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 13 1 4 6983776800 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 13 1 5 6983776800 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 13 1 6 6983776800 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 13 1 7 6983776800 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 13 1 8 6983776800 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 13 1 9 6983776800 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 13 1 10 6983776800 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 13 1 11 6983776800 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 13 1 12 6983776800 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 13 1 13 6983776800 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 13 1 14 6983776800 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 13 1 15 6983776800 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 13 1 16 6983776800 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 13 1 17 6983776800 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 13 1 18 6983776800 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 13 1 19 6983776800 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 13 1 20 6983776800 = true := by
  decide +kernel

theorem exactSample_13_1 :
    ramseyMaxGap ((13 : ℕ) : ℝ) 21 (((1 : ℕ) : ℝ)/10) =
      ((6983776800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 13 1 (by decide) 6983776800 25607181600 ?_ witnessGap
  intro column
  fin_cases column
  · exact cover_0
  · exact cover_1
  · exact cover_2
  · exact cover_3
  · exact cover_4
  · exact cover_5
  · exact cover_6
  · exact cover_7
  · exact cover_8
  · exact cover_9
  · exact cover_10
  · exact cover_11
  · exact cover_12
  · exact cover_13
  · exact cover_14
  · exact cover_15
  · exact cover_16
  · exact cover_17
  · exact cover_18
  · exact cover_19
  · exact cover_20
