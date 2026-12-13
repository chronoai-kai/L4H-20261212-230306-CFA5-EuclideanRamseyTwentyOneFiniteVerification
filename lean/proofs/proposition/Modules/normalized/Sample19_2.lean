import NatCertificate

private theorem witnessPoints :
    intSortedPoints (19 * maximumGapScale : ℕ) 21
      (2 * (maximumGapScale / 10) : ℕ) 12803590800 =
      [0, 0, 465585120, 465585120, 1629547920, 1629547920, 2327925600, 12803590800, 12803590800, 16761064320, 16761064320, 20252952720, 20252952720, 23977633680, 23977633680, 29797447680, 29797447680, 30961410480, 30961410480, 39109150080, 39109150080] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 19 2 12803590800 = 10475665200 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 19 2 0 10475665200 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 19 2 1 10475665200 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 19 2 2 10475665200 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 19 2 3 10475665200 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 19 2 4 10475665200 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 19 2 5 10475665200 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 19 2 6 10475665200 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 19 2 7 10475665200 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 19 2 8 10475665200 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 19 2 9 10475665200 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 19 2 10 10475665200 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 19 2 11 10475665200 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 19 2 12 10475665200 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 19 2 13 10475665200 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 19 2 14 10475665200 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 19 2 15 10475665200 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 19 2 16 10475665200 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 19 2 17 10475665200 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 19 2 18 10475665200 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 19 2 19 10475665200 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 19 2 20 10475665200 = true := by
  decide +kernel

theorem exactSample_19_2 :
    ramseyMaxGap ((19 : ℕ) : ℝ) 21 (((2 : ℕ) : ℝ)/10) =
      ((10475665200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 19 2 (by decide) 10475665200 12803590800 ?_ witnessGap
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
