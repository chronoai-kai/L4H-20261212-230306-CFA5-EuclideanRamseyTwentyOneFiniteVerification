import NatCertificate

private theorem witnessPoints :
    intSortedPoints (34 * maximumGapScale : ℕ) 21
      (39 * (maximumGapScale / 10) : ℕ) 48853181520 =
      [0, 3658168800, 4655851200, 5986094400, 9178678080, 12171725280, 13235919840, 21217379040, 24276938400, 26205791040, 28267668000, 28267668000, 46758048480, 55072068480, 57067433280, 57399994080, 60126992640, 61191187200, 68374500480, 69372182880, 73828497600] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 34 39 48853181520 = 18490380480 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 34 39 0 18490380480 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 34 39 1 18490380480 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 34 39 2 18490380480 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 34 39 3 18490380480 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 34 39 4 18490380480 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 34 39 5 18490380480 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 34 39 6 18490380480 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 34 39 7 18490380480 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 34 39 8 18490380480 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 34 39 9 18490380480 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 34 39 10 18490380480 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 34 39 11 18490380480 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 34 39 12 18490380480 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 34 39 13 18490380480 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 34 39 14 18490380480 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 34 39 15 18490380480 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 34 39 16 18490380480 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 34 39 17 18490380480 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 34 39 18 18490380480 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 34 39 19 18490380480 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 34 39 20 18490380480 = true := by
  decide +kernel

theorem exactSample_34_39 :
    ramseyMaxGap ((34 : ℕ) : ℝ) 21 (((39 : ℕ) : ℝ)/10) =
      ((18490380480 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 34 39 (by decide) 18490380480 48853181520 ?_ witnessGap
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
