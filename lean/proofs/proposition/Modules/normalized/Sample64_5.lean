import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 931170240 (.node 332560800 (.node 77597520 (.leaf 0) (.leaf 317444400)) (.node 740703600 (.leaf 698377680) (.leaf 805820400))) (.node 1551950400 (.node 1422621200 (.leaf 1409007600) (.leaf 1496523600)) (.node 1681279600 (.leaf 1662804000) (.leaf 1848646800))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 64 5 32590958400) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3259095840 (.node 2660486400 (.node 2405523120 (.leaf 2327925600) (.leaf 2645370000)) (.node 3026303280 (.leaf 2954674800) (.leaf 3133746000))) (.node 3990729600 (.node 3824449200 (.leaf 3750546800) (.leaf 3879876000)) (.node 4157010000 (.leaf 4009205200) (.leaf 4176572400))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 64 5 32590958400) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1862340480 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 64 5 32590958400) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 6152374800 (.node 5282600400 (.node 4973295600 (.leaf 4655851200) (.leaf 4988412000)) (.node 5461671600 (.leaf 5354228880) (.leaf 6078472400))) (.node 6484935600 (.node 6318655200 (.leaf 6207801600) (.leaf 6337130800)) (.node 6518191680 (.leaf 6504498000) (.leaf 6595789200))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 64 5 32590958400) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 8284676400 (.node 7501093600 (.node 6983776800 (.leaf 6922515600) (.leaf 7301221200)) (.node 7682154480 (.leaf 7610526000) (.leaf 7789597200))) (.node 8665056400 (.node 8535727200 (.leaf 8480300400) (.leaf 8646580800)) (.node 8846117280 (.leaf 8812861200) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 64 5 32590958400) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6877962000 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 64 5 32590958400) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4190266080 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 64 5 32590958400) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 10010080080 (.node 9629146800 (.node 9250441200 (.leaf 9205887600) (.leaf 9311702400)) (.node 9829019200 (.leaf 9777287520) (.leaf 9938451600))) (.node 10808226000 (.node 10612602000 (.leaf 10087677600) (.leaf 10630860240)) (.node 10974506400 (.leaf 10863652800) (.leaf 10992982000))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 64 5 32590958400) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 12266377200 (.node 11639628000 (.node 11251640400 (.leaf 11174042880) (.leaf 11533813200)) (.node 12105213120 (.leaf 11957072400) (.leaf 12156944800))) (.node 12940527600 (.node 12338005680 (.leaf 12304749600) (.leaf 12415603200)) (.node 13136151600 (.leaf 12958785840) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 64 5 32590958400) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 11140786800 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 64 5 32590958400) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 14284998000 (.node 13501968480 (.node 13320907600 (.leaf 13302432000) (.leaf 13468712400)) (.node 13861738800 (.leaf 13579566000) (.leaf 13967553600))) (.node 14632675200 (.node 14433138720 (.leaf 14415231600) (.leaf 14594302800)) (.node 14743528800 (.leaf 14665931280) (.leaf 14763949200))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 64 5 32590958400) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 15907491600 (.node 15648833200 (.node 15519504000 (.leaf 15286711440) (.leaf 15630357600)) (.node 15796638000 (.leaf 15778162400) (.leaf 15829894080))) (.node 16761064320 (.node 16295479200 (.leaf 16189664400) (.leaf 16743157200)) (.node 16960600800 (.leaf 16922228400) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 64 5 32590958400) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 15268453200 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 64 5 32590958400) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 13191578400 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 64 5 32590958400) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 8923714800 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 64 5 32590958400) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 18124563600 (.node 17614637040 (.node 17071454400 (.leaf 17048631600) (.leaf 17091874800)) (.node 17976758800 (.leaf 17847429600) (.leaf 18106088000))) (.node 18623404800 (.node 18235417200 (.leaf 18157819680) (.leaf 18517590000)) (.node 19071082800 (.leaf 18856197360) (.leaf 19088989920))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 64 5 32590958400) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 20434013600 (.node 19399380000 (.node 19321782480 (.leaf 19288526400) (.leaf 19376557200)) (.node 20304684400 (.leaf 19942562640) (.leaf 20422256400))) (.node 20951330400 (.node 20563342800 (.leaf 20452489200) (.leaf 20845515600)) (.node 21399008400 (.leaf 21184122960) (.leaf 21416915520))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 64 5 32590958400) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 19250154000 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 64 5 32590958400) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 22780414800 (.node 22270488240 (.node 21704482800 (.leaf 21649708080) (.leaf 21727305600)) (.node 22632610000 (.leaf 22605382800) (.leaf 22750182000))) (.node 23279256000 (.node 22946695200 (.leaf 22891268400) (.leaf 23173441200)) (.node 23726934000 (.leaf 23512048560) (.leaf 23744841120))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 64 5 32590958400) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 25219194000 (.node 24676011360 (.node 24032408400 (.leaf 23977633680) (.leaf 24055231200)) (.node 25078107600 (.leaf 24933308400) (.leaf 25108340400))) (.node 25607181600 (.node 25440901200 (.leaf 25274620800) (.leaf 25501366800)) (.node 25839974160 (.leaf 25812586800) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 64 5 32590958400) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 23944377600 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 64 5 32590958400) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 21616452000 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 64 5 32590958400) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 27547119600 (.node 26383156800 (.node 26072766720 (.leaf 26054859600) (.leaf 26272303200)) (.node 27406033200 (.leaf 27003936960) (.leaf 27436266000))) (.node 27935107200 (.node 27768826800 (.leaf 27602546400) (.leaf 27829292400)) (.node 28167899760 (.leaf 28140512400) (.leaf 28203714000))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 64 5 32590958400) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 29875045200 (.node 29331862560 (.node 28711082400 (.leaf 28400692320) (.leaf 28866277440)) (.node 29733958800 (.leaf 29487057600) (.leaf 29764191600))) (.node 30263032800 (.node 30096752400 (.leaf 29930472000) (.leaf 30133703600)) (.node 30468438000 (.leaf 30446816400) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 64 5 32590958400) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 28382785200 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 64 5 32590958400) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 32092117200 (.node 31039008000 (.node 30710710800 (.leaf 30531639600) (.leaf 30728617920)) (.node 31814983200 (.leaf 31659788160) (.leaf 32061884400))) (.node 32424678000 (.node 32258397600 (.leaf 32202970800) (.leaf 32332300000)) (.node 32590958400 (.leaf 32461629200) (.leaf 32774742000))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 64 5 32590958400) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 34142908800 (.node 33366933600 (.node 32859565200 (.leaf 32823750960) (.leaf 33056543520)) (.node 33966550800 (.leaf 33588640800) (.leaf 33987713760))) (.node 34576542000 (.node 34420042800 (.leaf 34389810000) (.leaf 34530896400)) (.node 34660225600 (.leaf 34586323200) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 64 5 32590958400) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 32796363600 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 64 5 32590958400) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 30495825360 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 64 5 32590958400) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 25875788400 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 64 5 32590958400) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 16993856880 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 64 5 32590958400) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 36315639360 (.node 35187490800 (.node 34918884000 (.leaf 34789554800) (.leaf 35151676560)) (.node 35916566400 (.leaf 35694859200) (.leaf 36294476400))) (.node 36904467600 (.node 36717735600 (.leaf 36470834400) (.leaf 36858822000)) (.node 36988151200 (.leaf 36914248800) (.leaf 37080529200))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 64 5 32590958400) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 38622402000 (.node 37515416400 (.node 37336345200 (.leaf 37246809600) (.leaf 37479602160)) (.node 38244492000 (.leaf 38022784800) (.leaf 38288250000))) (.node 39186747600 (.node 38798760000 (.leaf 38643564960) (.leaf 39045661200)) (.node 39408454800 (.leaf 39232393200) (.leaf 39445406000))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 64 5 32590958400) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 37117480400 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 64 5 32590958400) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 40616175600 (.node 40350710400 (.node 39807527760 (.leaf 39664270800) (.leaf 39843342000)) (.node 40572417600 (.leaf 40428307920) (.leaf 40609368800))) (.node 41373586800 (.node 40971490560 (.leaf 40950327600) (.leaf 41126685600)) (.node 41560318800 (.leaf 41514673200) (.leaf 41736380400))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 64 5 32590958400) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 42937294400 (.node 42171267600 (.node 41992196400 (.leaf 41902660800) (.leaf 42135453360)) (.node 42756233520 (.leaf 42678636000) (.leaf 42900343200))) (.node 43454611200 (.node 43299416160 (.leaf 43278253200) (.leaf 43340497200)) (.node 43842598800 (.leaf 43765001280) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 64 5 32590958400) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 41773331600 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 64 5 32590958400) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 39574735200 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 64 5 32590958400) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 45606178800 (.node 44463378960 (.node 44230586400 (.leaf 44101257200) (.leaf 44320122000)) (.node 45228268800 (.leaf 45084159120) (.leaf 45265220000))) (.node 46129683600 (.node 45668422800 (.leaf 45627341760) (.leaf 45782536800)) (.node 46392231600 (.leaf 46170524400) (.leaf 46429182800))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 64 5 32590958400) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 47934104400 (.node 46791304560 (.node 46687841200 (.leaf 46648047600) (.leaf 46724792400)) (.node 47510845200 (.leaf 47412084720) (.leaf 47556194400))) (.node 48457609200 (.node 47996348400 (.leaf 47955267360) (.leaf 48110462400)) (.node 48720157200 (.leaf 48653645040) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 64 5 32590958400) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 46558512000 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 64 5 32590958400) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 49838770800 (.node 49015766800 (.node 48886437600 (.leaf 48796902000) (.leaf 48975973200)) (.node 49119230160 (.leaf 49052718000) (.leaf 49740010320))) (.node 50981570640 (.node 50324274000 (.leaf 50262030000) (.leaf 50360790480)) (.node 51085034000 (.leaf 51048082800) (.leaf 51124827600))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 64 5 32590958400) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 103359896640 (.node 103204701600 (.node 102908005200 (.leaf 102894311520) (.leaf 103075372400)) (.node 103334030800 (.leaf 103260128400) (.leaf 103347644400))) (.node 103980676800 (.node 103825481760 (.leaf 103592689200) (.leaf 103950831600)) (.node 104058274320 (.leaf 104015948400) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 64 5 32590958400) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 51214363200 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 64 5 32590958400) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 48757108400 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 64 5 32590958400) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 44064306000 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 64 5 32590958400) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 105588054000 (.node 104756652000 (.node 104679054480 (.leaf 104439207600) (.leaf 104688183600)) (.node 105403298000 (.leaf 105222237120) (.leaf 105532627200))) (.node 106153407360 (.node 105920614800 (.leaf 105661956400) (.leaf 106099686000)) (.node 106308602400 (.leaf 106278757200) (.leaf 106343874000))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 64 5 32590958400) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 107860552800 (.node 107006980080 (.node 106767133200 (.leaf 106752016800) (.leaf 106825919200)) (.node 107084577600 (.leaf 107016109200) (.leaf 107550162720))) (.node 108248540400 (.node 107989882000 (.leaf 107915979600) (.leaf 108082260000)) (.node 108481332960 (.leaf 108427611600) (.leaf 108606682800))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 64 5 32590958400) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 106386199920 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 64 5 32590958400) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 109344034800 (.node 109079942400 (.node 108714125520 (.leaf 108671799600) (.leaf 108861152400)) (.node 109153844800 (.leaf 109095058800) (.leaf 109334905680))) (.node 110243905200 (.node 109955685840 (.leaf 109412503200) (.leaf 110188478400)) (.node 110410185600 (.leaf 110317807600) (.leaf 110576466000))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 64 5 32590958400) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 111481770400 (.node 110999725200 (.node 110934608400 (.leaf 110809258560) (.leaf 110964453600)) (.node 111189078000 (.leaf 111042051120) (.leaf 111407868000))) (.node 112283611440 (.node 111671960400 (.leaf 111662831280) (.leaf 111740428800)) (.node 112571830800 (.leaf 112516404000) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 64 5 32590958400) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 110755537200 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 64 5 32590958400) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 108636528000 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 64 5 32590958400) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 113452138800 (.node 113137184160 (.node 112904391600 (.leaf 112738111200) (.leaf 113083462800)) (.node 113327650800 (.leaf 113292379200) (.leaf 113369976720))) (.node 114899756400 (.node 114611537040 (.leaf 114068354400) (.leaf 114844329600)) (.node 115066036800 (.leaf 114973658800) (.leaf 115102988000))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 64 5 32590958400) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 116939462640 (.node 115655576400 (.node 115465109760 (.leaf 115411388400) (.leaf 115620304800)) (.node 116396280000 (.leaf 115780064400) (.leaf 116702586000))) (.node 117393962400 (.node 117227682000 (.leaf 117172255200) (.leaf 117301584400)) (.node 117560242800 (.leaf 117430913600) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 64 5 32590958400) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 115232317200 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 64 5 32590958400) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 119267388240 (.node 118107990000 (.node 117948230400 (.leaf 117793035360) (.leaf 117983502000)) (.node 118724205600 (.leaf 118258620480) (.leaf 119030511600))) (.node 119758839200 (.node 119629510000 (.leaf 119555607600) (.leaf 119721888000)) (.node 120067239600 (.leaf 119888168400) (.leaf 120120960960))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 64 5 32590958400) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 122395165200 (.node 121595313840 (.node 120435915600 (.leaf 120311427600) (.leaf 121052131200)) (.node 122049813600 (.leaf 121957435600) (.leaf 122216094000))) (.node 123380056800 (.node 122604081600 (.leaf 122448886560) (.leaf 122639353200)) (.node 125707982400 (.leaf 124544019600) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 64 5 32590958400) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 120276156000 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 64 5 32590958400) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 117739314000 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 64 5 32590958400) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 112645733200 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 64 5 32590958400) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 104424091200 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 64 5 32590958400) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 34752603600 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 64 5 32590958400) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (64 * maximumGapScale : ℕ) 21
      (5 * (maximumGapScale / 10) : ℕ) 51214363200 =
      [0, 0, 12803590800, 12803590800, 31426995600, 31426995600, 40738698000, 40738698000, 41902660800, 41902660800, 74493619200, 74493619200, 96608912400, 96608912400, 97772875200, 97772875200, 111740428800, 111740428800, 116396280000, 133855722000, 133855722000] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 64 5 51214363200 = 32590958400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 64 5 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 64 5 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 64 5 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 64 5 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 64 5 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 64 5 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 64 5 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 64 5 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 64 5 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 64 5 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 64 5 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 64 5 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 64 5 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 64 5 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 64 5 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 64 5 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 64 5 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 64 5 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 64 5 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 64 5 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 64 5 20 phases = true := by
  decide +kernel

theorem exactSample_64_5 :
    ramseyMaxGap ((64 : ℕ) : ℝ) 21 (((5 : ℕ) : ℝ)/10) =
      ((32590958400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 64 5 (by decide) 32590958400 51214363200 phases ?_ phasesBound witnessGap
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
