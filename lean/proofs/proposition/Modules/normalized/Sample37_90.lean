import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 775975200 (.node 465585120 (.node 258658400 (.node 232792560 (.leaf 0) .empty) (.leaf 332560800)) (.node 665121600 (.leaf 498841200) (.leaf 698377680))) (.node 905304400 (.node 857656800 (.node 846518400 (.leaf 821620800) .empty) (.leaf 872972100)) (.node 969969000 (.leaf 931170240) (.leaf 997682400))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 37 90 20951330400) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1939938000 (.node 1662804000 (.node 1551950400 (.node 1293292000 (.leaf 1269777600) .empty) (.leaf 1611640800)) (.node 1790712000 (.leaf 1693036800) (.leaf 1862340480))) (.node 2133931800 (.node 2036934900 (.leaf 1995364800) (.leaf 2069267200)) (.node 2190988800 (.leaf 2172730560) (.leaf 2327925600))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 37 90 20951330400) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1163962800 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 37 90 20951330400) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 3174444000 (.node 2993047200 (.node 2826766800 (.node 2793510720 (.leaf 2660486400) .empty) (.leaf 2845242400)) (.node 3103900800 (.leaf 3026303280) (.leaf 3159327600))) (.node 3297894600 (.node 3233230000 (.leaf 3200897700) (.leaf 3259095840)) (.node 3491888400 (.leaf 3325608000) (.leaf 3560356800))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 37 90 20951330400) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 4288284000 (.node 4020962400 (.node 3928374450 (.node 3879876000 (.leaf 3760495200) .empty) (.leaf 3939566400)) (.node 4190266080 (.leaf 4118637600) (.leaf 4267863600))) (.node 4461857400 (.node 4364860500 (.leaf 4323290400) (.leaf 4444221600)) (.node 4518914400 (.leaf 4500656160) (.leaf 4655851200))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 37 90 20951330400) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 3597703200 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 37 90 20951330400) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2586584000 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 37 90 20951330400) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 5528823300 (.node 5354228880 (.node 5173168000 (.node 5121436320 (.leaf 5092337250) .empty) (.leaf 5320972800)) (.node 5431826400 (.leaf 5390985600) (.leaf 5487253200))) (.node 5819814000 (.node 5653533600 (.node 5625820200 (.leaf 5587021440) .empty) (.leaf 5690484800)) (.node 5909349600 (.leaf 5888282400) (.leaf 5925628800))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 37 90 20951330400) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 6789783000 (.node 6518191680 (.node 6267492000 (.node 6256300050 (.leaf 6207801600) .empty) (.leaf 6348888000)) (.node 6692786100 (.leaf 6651216000) (.leaf 6772147200))) (.node 7294166880 (.node 6983776800 (.leaf 6854447600) (.leaf 7257650400)) (.node 7420262850 (.leaf 7332965640) (.leaf 7449361920))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 37 90 20951330400) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 6088420800 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 37 90 20951330400) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 8147739600 (.node 7914947040 (.node 7815178800 (.node 7682154480 (.leaf 7648898400) .empty) (.leaf 7856748900)) (.node 7981459200 (.leaf 7953745800) (.leaf 8018410400))) (.node 8416346400 (.node 8314020000 (.leaf 8237275200) (.leaf 8380532160)) (.node 8584225650 (.leaf 8535727200) (.leaf 8627018400))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 37 90 20951330400) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 9585576000 (.node 9100072800 (.node 8846117280 (.node 8821612800 (.leaf 8794385600) .empty) (.leaf 8979141600)) (.node 9311702400 (.leaf 9117708600) (.leaf 9523332000))) (.node 9976824000 (.node 9829019200 (.leaf 9622092480) (.leaf 9924314400)) (.node 10242872640 (.leaf 10087677600) (.leaf 10309384800))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 37 90 20951330400) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 8676813600 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 37 90 20951330400) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 7501093600 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 37 90 20951330400) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 4914509600 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 37 90 20951330400) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 11122311200 (.node 10744272000 (.node 10641945600 (.node 10565200800 (.leaf 10475665200) .empty) (.leaf 10708457760)) (.node 10954944000 (.leaf 10863652800) (.leaf 11004739200))) (.node 23473249800 (.node 11639628000 (.node 11427998400 (.leaf 11329237920) .empty) (.leaf 23434451040)) (.node 23570246700 (.leaf 23524300800) (.leaf 23637398400))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 37 90 20951330400) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 24313889600 (.node 23944377600 (.node 23827003200 (.node 23816469600 (.leaf 23744841120) .empty) (.leaf 23861237400)) (.node 24055231200 (.leaf 23995540800) (.leaf 24210426240))) (.node 24676011360 (.node 24520816320 (.leaf 24337404000) (.leaf 24559615080)) (.node 24760663200 (.leaf 24734209500) (.leaf 24785560800))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 37 90 20951330400) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 23667243600 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 37 90 20951330400) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 25374389040 (.node 25141596480 (.node 25025200200 (.node 24942060000 (.leaf 24908803920) .empty) (.leaf 25108340400)) (.node 25274620800 (.leaf 25183922400) (.leaf 25348523200))) (.node 25898172300 (.node 25607181600 (.leaf 25461686250) (.leaf 25786252800)) (.node 25995169200 (.leaf 25965324000) (.leaf 26072766720))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 37 90 20951330400) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 26665329600 (.node 26538351840 (.node 26272303200 (.node 26189163000 (.leaf 26154928800) .empty) (.leaf 26383156800)) (.node 26625649050 (.leaf 26604864000) (.leaf 26641815200))) (.node 27088588800 (.node 26954928000 (.leaf 26848741920) (.leaf 27062135100)) (.node 27269985600 (.leaf 27159132000) (.leaf 27353125800))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 37 90 20951330400) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 26144395200 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 37 90 20951330400) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 24831206400 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 37 90 20951330400) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 27935107200 (.node 27676448800 (.node 27524296800 (.node 27511848000 (.leaf 27469522080) .empty) (.leaf 27602546400)) (.node 27768826800 (.leaf 27702314640) (.leaf 27789611850))) (.node 28293249600 (.node 28114178400 (.leaf 28057629600) (.leaf 28226097900)) (.node 28517088600 (.leaf 28323094800) (.leaf 28555887360))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 37 90 20951330400) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 29487057600 (.node 28969740800 (.node 28932789600 (.node 28893664800 (.leaf 28866277440) .empty) (.leaf 28953574650)) (.node 29390060700 (.leaf 29176667520) (.leaf 29416514400))) (.node 29839773600 (.node 29681051400 (.leaf 29616386800) (.leaf 29797447680)) (.node 29930472000 (.leaf 29852222400) (.leaf 30004374400))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 37 90 20951330400) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 28711082400 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 37 90 20951330400) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 30883812960 (.node 30621175200 (.node 30263032800 (.node 30117537450 (.leaf 30096752400) .empty) (.leaf 30442104000)) (.node 30780349600 (.leaf 30651020400) (.leaf 30845014200))) (.node 31297666400 (.node 31221590400 (.leaf 31194203040) (.leaf 31260715200)) (.node 31556324800 (.leaf 31488256800) (.leaf 31659788160))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 37 90 20951330400) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 32424678000 (.node 32202970800 (.node 32125373280 (.node 32008977000 (.leaf 31944312400) .empty) (.leaf 32167699200)) (.node 32358165840 (.leaf 32258397600) (.leaf 32411887200))) (.node 32823750960 (.node 32757238800 (.leaf 32590958400) (.leaf 32770029600)) (.node 32978946000 (.leaf 32923519200) (.leaf 33014217600))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 37 90 20951330400) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 31814983200 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 37 90 20951330400) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 30030240240 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 37 90 20951330400) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 27436266000 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 37 90 20951330400) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 10386129600 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 37 90 20951330400) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 33960326400 (.node 33588640800 (.node 33366933600 (.node 33211738560 (.leaf 33172939800) .empty) (.leaf 33522128640)) (.node 33884250400 (.leaf 33625592000) (.leaf 33921201600))) (.node 34401567200 (.node 34298103840 (.node 34142908800 (.leaf 33987713760) .empty) (.leaf 34336902600)) (.node 34530896400 (.leaf 34495624800) (.leaf 34586323200))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 37 90 20951330400) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 35565530000 (.node 35251444800 (.node 35085164400 (.node 34918884000 (.leaf 34739812800) .empty) (.leaf 35151676560)) (.node 35384469120 (.leaf 35342143200) (.leaf 35500865400))) (.node 36021585600 (.node 35765402400 (.leaf 35694859200) (.leaf 36005249280)) (.node 36228342150 (.leaf 36212176000) (.leaf 36249127200))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 37 90 20951330400) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 34686091440 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 37 90 20951330400) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 37124287200 (.node 36858822000 (.node 36664828200 (.node 36626029440 (.leaf 36315639360) .empty) (.leaf 36729492800)) (.node 36955818900 (.leaf 36888667200) (.leaf 37067738400))) (.node 37479602160 (.node 37392304950 (.leaf 37246809600) (.leaf 37413090000)) (.node 37579370400 (.leaf 37505468000) (.leaf 37657620000))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 37 90 20951330400) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 38556267750 (.node 38093328000 (.node 37911931200 (.node 37828791000 (.leaf 37712394720) .empty) (.leaf 38022784800)) (.node 38333174880 (.leaf 38119781700) (.leaf 38540101600))) (.node 38909613600 (.node 38643564960 (.leaf 38577052800) (.leaf 38798760000)) (.node 38992753800 (.leaf 38953955040) (.leaf 39026988000))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 37 90 20951330400) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 37670068800 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 37 90 20951330400) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 36288252000 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 37 90 20951330400) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 39833393600 (.node 39574735200 (.node 39283744500 (.node 39216592800 (.leaf 39186747600) .empty) (.leaf 39395664000)) (.node 39741015600 (.leaf 39720230550) (.leaf 39807527760))) (.node 40040320320 (.node 39985545600 (.leaf 39907296000) (.leaf 39997994400)) (.node 40156716600 (.leaf 40073576400) (.leaf 40239856800))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 37 90 20951330400) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 40971490560 (.node 40661100480 (.node 40447707300 (.node 40421253600 (.leaf 40350710400) .empty) (.leaf 40554914400)) (.node 40868027200 (.leaf 40844512800) (.leaf 40884193350))) (.node 41354913600 (.node 41237539200 (.leaf 41126685600) (.leaf 41320679400)) (.node 41437075680 (.leaf 41365447200) (.leaf 41514673200))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 37 90 20951330400) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 40273112880 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 37 90 20951330400) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 42325920000 (.node 41902660800 (.node 41747465760 (.node 41657616000 (.leaf 41611670100) .empty) (.leaf 41786264520)) (.node 42161319200 (.leaf 42135453360) (.leaf 42235221600))) (.node 42567782400 (.node 42401502000 (.leaf 42368245920) (.leaf 42484642200)) (.node 42678636000 (.leaf 42601038480) (.leaf 42724281600))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 37 90 20951330400) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 43565464800 (.node 43195952800 (.node 42872629800 (.node 42833831040 (.leaf 42775632900) .empty) (.leaf 43172438400)) (.node 43454611200 (.leaf 43299416160) (.leaf 43514301600))) (.node 43842598800 (.node 43693372800 (.leaf 43595697600) (.leaf 43765001280)) (.node 43939595700 (.leaf 43872444000) (.leaf 43971928000))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 37 90 20951330400) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 42749179200 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 37 90 20951330400) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 41544518400 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 37 90 20951330400) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 39037521600 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 37 90 20951330400) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 44928964080 (.node 44563147200 (.node 44230586400 (.node 44093649600 (.leaf 44075391360) .empty) (.leaf 44489244800)) (.node 44729427600 (.leaf 44696171520) (.leaf 44895708000))) (.node 45088243200 (.node 45061988400 (.node 45052207200 (.leaf 45006561600) .empty) (.leaf 45077104800)) (.node 45135890800 (.leaf 45103558500) (.leaf 45161756640))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 37 90 20951330400) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 46021298400 (.node 45782536800 (.node 45500364000 (.node 45394549200 (.leaf 45228268800) .empty) (.leaf 45663156000)) (.node 45893390400 (.leaf 45842227200) (.leaf 45923623200))) (.node 46225951200 (.node 46170524400 (.leaf 46092926880) (.leaf 46190944800)) (.node 46299853600 (.leaf 46267521300) (.leaf 46364518200))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 37 90 20951330400) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 45200555400 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 37 90 20951330400) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 47256889680 (.node 46994998050 (.node 46817170400 (.node 46558512000 (.leaf 46421575200) .empty) (.leaf 46891072800)) (.node 47075828800 (.leaf 47024097120) (.leaf 47223633600))) (.node 47489682240 (.node 47389914000 (.leaf 47334487200) (.leaf 47431484100)) (.node 47556194400 (.leaf 47528481000) (.leaf 47722474800))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 37 90 20951330400) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 48553876800 (.node 48170152800 (.node 48110462400 (.node 47991081600 (.leaf 47828289600) .empty) (.leaf 48158960850)) (.node 48420852480 (.leaf 48251548800) (.leaf 48498450000))) (.node 48757108400 (.node 48674808000 (.leaf 48595446900) (.leaf 48692443800)) (.node 49145096000 (.leaf 48886437600) (.leaf 49160311200))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 37 90 20951330400) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 47790943200 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 37 90 20951330400) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 46403316960 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 37 90 20951330400) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 49856406600 (.node 49621572000 (.node 49551559200 (.node 49403754400 (.leaf 49352022720) .empty) (.leaf 49584815280)) (.node 49759409700 (.leaf 49717839600) (.leaf 49817607840))) (.node 50118868800 (.node 49921071200 (.leaf 49884120000) (.leaf 50050400400)) (.node 50156215200 (.leaf 50139936000) (.leaf 50216680800))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 37 90 20951330400) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 50748778080 (.node 50498078400 (.node 50438388000 (.node 50399589240 (.leaf 50319007200) .empty) (.leaf 50486886450)) (.node 50697046400 (.leaf 50579474400) (.leaf 50724273600))) (.node 51020369400 (.node 50923372500 (.leaf 50881802400) (.leaf 51002733600)) (.node 51214363200 (.leaf 51085034000) (.leaf 51425992800))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 37 90 20951330400) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 50283192960 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 37 90 20951330400) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 52184332200 (.node 51912740880 (.node 51731680000 (.node 51650849250 (.leaf 51524753280) .empty) (.leaf 51879484800)) (.node 52045765200 (.leaf 51990338400) (.leaf 52145533440))) (.node 52467861600 (.node 52288790400 (.leaf 52212045600) (.leaf 52378326000)) (.node 52611118560 (.leaf 52544606400) (.leaf 52646932800))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 37 90 20951330400) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 54059605600 (.node 53330659200 (.node 53024972000 (.node 52907400000 (.leaf 52857604800) .empty) (.leaf 53231898720)) (.node 53753918400 (.leaf 53542288800) (.leaf 53852678880))) (.node 54473459040 (.node 54226972800 (.leaf 54154900800) (.leaf 54318264000)) (.node 54616716000 (.leaf 54539971200) (.leaf 54706251600))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 37 90 20951330400) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 52766313600 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 37 90 20951330400) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 51488236800 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 37 90 20951330400) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 49322923650 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 37 90 20951330400) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 44036592600 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 37 90 20951330400) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 33056543520 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 37 90 20951330400) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (37 * maximumGapScale : ℕ) 21
      (90 * (maximumGapScale / 10) : ℕ) 11639628000 =
      [0, 0, 6983776800, 6983776800, 11639628000, 11639628000, 20951330400, 20951330400, 27935107200, 30263032800, 30263032800, 34918884000, 34918884000, 37246809600, 37246809600, 48886437600, 48886437600, 53542288800, 53542288800, 65181916800, 65181916800] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 37 90 11639628000 = 20951330400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 37 90 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 37 90 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 37 90 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 37 90 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 37 90 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 37 90 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 37 90 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 37 90 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 37 90 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 37 90 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 37 90 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 37 90 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 37 90 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 37 90 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 37 90 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 37 90 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 37 90 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 37 90 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 37 90 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 37 90 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 37 90 20 phases = true := by
  decide +kernel

theorem exactSample_37_90 :
    ramseyMaxGap ((37 : ℕ) : ℝ) 21 (((90 : ℕ) : ℝ)/10) =
      ((20951330400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 37 90 (by decide) 20951330400 11639628000 phases ?_ phasesBound witnessGap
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
