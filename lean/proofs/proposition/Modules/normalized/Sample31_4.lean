import NatCertificate

private theorem witnessPoints :
    intSortedPoints (31 * maximumGapScale : ℕ) 21
      (4 * (maximumGapScale / 10) : ℕ) 46674908280 =
      [0, 0, 3841077240, 9660891240, 12803590800, 14898723840, 17459442000, 19903763880, 23395652280, 24559615080, 25141596480, 27469522080, 28517088600, 29681051400, 30030240240, 32008977000, 47256889680, 47256889680, 60642461880, 65181916800, 68091823800] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 31 4 46674908280 = 15247912680 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 31 4 0 15247912680 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 31 4 1 15247912680 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 31 4 2 15247912680 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 31 4 3 15247912680 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 31 4 4 15247912680 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 31 4 5 15247912680 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 31 4 6 15247912680 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 31 4 7 15247912680 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 31 4 8 15247912680 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 31 4 9 15247912680 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 31 4 10 15247912680 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 31 4 11 15247912680 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 31 4 12 15247912680 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 31 4 13 15247912680 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 31 4 14 15247912680 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 31 4 15 15247912680 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 31 4 16 15247912680 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 31 4 17 15247912680 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 31 4 18 15247912680 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 31 4 19 15247912680 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 31 4 20 15247912680 = true := by
  decide +kernel

theorem exactSample_31_4 :
    ramseyMaxGap ((31 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ)/10) =
      ((15247912680 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 31 4 (by decide) 15247912680 46674908280 ?_ witnessGap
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
