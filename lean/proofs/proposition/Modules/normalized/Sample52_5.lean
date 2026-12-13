import NatCertificate

private theorem witnessPoints :
    intSortedPoints (52 * maximumGapScale : ℕ) 21
      (5 * (maximumGapScale / 10) : ℕ) 30194564400 =
      [0, 11228817600, 11502691200, 16021605600, 19034215200, 19992772800, 19992772800, 47106259200, 47790943200, 56007151200, 62032370400, 65866600800, 66277411200, 75315240000, 75452176800, 89693604000, 94760265600, 95581886400, 102702600000, 118176458400, 118724205600] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 52 5 30194564400 = 27113486400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 52 5 0 27113486400 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 52 5 1 27113486400 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 52 5 2 27113486400 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 52 5 3 27113486400 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 52 5 4 27113486400 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 52 5 5 27113486400 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 52 5 6 27113486400 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 52 5 7 27113486400 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 52 5 8 27113486400 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 52 5 9 27113486400 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 52 5 10 27113486400 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 52 5 11 27113486400 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 52 5 12 27113486400 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 52 5 13 27113486400 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 52 5 14 27113486400 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 52 5 15 27113486400 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 52 5 16 27113486400 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 52 5 17 27113486400 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 52 5 18 27113486400 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 52 5 19 27113486400 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 52 5 20 27113486400 = true := by
  decide +kernel

theorem exactSample_52_5 :
    ramseyMaxGap ((52 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((27113486400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 52 5 (by decide) 27113486400 30194564400 ?_ witnessGap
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
