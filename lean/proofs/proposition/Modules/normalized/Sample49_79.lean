import NatCertificate

private theorem witnessPoints :
    intSortedPoints (49 * maximumGapScale : ℕ) 21
      (79 * (maximumGapScale / 10) : ℕ) 30030240240 =
      [0, 2793510720, 27935107200, 27935107200, 29331862560, 37712394720, 41902660800, 58663725120, 65181916800, 65647501920, 65647501920, 67975427520, 70303353120, 71234523360, 74493619200, 81477396000, 86598832320, 88461172800, 90789098400, 94513779360, 106153407360] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 49 79 30030240240 = 25141596480 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 49 79 0 25141596480 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 49 79 1 25141596480 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 49 79 2 25141596480 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 49 79 3 25141596480 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 49 79 4 25141596480 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 49 79 5 25141596480 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 49 79 6 25141596480 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 49 79 7 25141596480 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 49 79 8 25141596480 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 49 79 9 25141596480 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 49 79 10 25141596480 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 49 79 11 25141596480 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 49 79 12 25141596480 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 49 79 13 25141596480 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 49 79 14 25141596480 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 49 79 15 25141596480 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 49 79 16 25141596480 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 49 79 17 25141596480 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 49 79 18 25141596480 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 49 79 19 25141596480 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 49 79 20 25141596480 = true := by
  decide +kernel

theorem exactSample_49_79 :
    ramseyMaxGap ((49 : ℕ) : ℝ) 21 (((79 : ℕ) : ℝ)/10) =
      ((25141596480 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 49 79 (by decide) 25141596480 30030240240 ?_ witnessGap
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
