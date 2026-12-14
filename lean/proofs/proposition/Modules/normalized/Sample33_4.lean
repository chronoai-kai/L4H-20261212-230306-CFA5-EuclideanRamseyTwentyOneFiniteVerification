import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 465585120 (.node 290990700 (.node 35814240 (.leaf 0) (.leaf 155195040)) (.node 358142400 (.leaf 310390080) (.leaf 383423040))) (.node 698377680 (.node 581981400 (.leaf 532097280) (.leaf 661620960)) (.node 853572720 (.leaf 731633760) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 33 4 17625722400) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 1629547920 (.node 1396755360 (.node 1177656480 (.leaf 931170240) (.leaf 1241560320)) (.node 1563035760 (.leaf 1463267520) .empty)) (.node 2153331180 (.node 1862340480 (.leaf 1658646990) (.leaf 1898154720)) (.node 2220482880 (.leaf 2194901280) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 33 4 17625722400) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 872972100 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 33 4 17625722400) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 2715913200 (.node 2523961440 (.node 2394437760 (.leaf 2327925600) (.leaf 2444321880)) (.node 2593974240 (.leaf 2560718160) .empty)) (.node 3039996960 (.node 2793510720 (.leaf 2735312580) (.leaf 3026303280)) (.node 3225839760 (.leaf 3103900800) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 33 4 17625722400) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 4057241760 (.node 3520987470 (.node 3425376240 (.leaf 3325608000) (.leaf 3491888400)) (.node 3760495200 (.leaf 3724680960) .empty)) (.node 4306662360 (.node 4190266080 (.leaf 4082823360) (.leaf 4256778240)) (.node 4423058640 (.leaf 4405151520) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 33 4 17625722400) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 3259095840 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 33 4 17625722400) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2245763520 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 33 4 17625722400) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 4966241280 (.node 4704860160 (.node 4597653060 (.leaf 4578253680) (.leaf 4655851200)) (.node 4902337440 (.leaf 4888643760) .empty)) (.node 5276631360 (.node 5121436320 (.leaf 5088180240) (.leaf 5187948480)) (.node 5383327950 (.leaf 5354228880) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 33 4 17625722400) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 6119118720 (.node 5936210280 (.node 5696570880 (.leaf 5622835680) (.leaf 5919582240)) (.node 6052606560 (.leaf 5945163840) .empty)) (.node 6459993540 (.node 6267492000 (.leaf 6169002840) (.leaf 6285399120)) (.node 6567200640 (.leaf 6518191680) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 33 4 17625722400) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 5587021440 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 33 4 17625722400) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 7216569360 (.node 6983776800 (.node 6828581760 (.leaf 6764677920) (.leaf 6950520720)) (.node 7138971840 (.leaf 7050288960) .empty)) (.node 7781922720 (.node 7449361920 (.leaf 7245668430) (.leaf 7558911360)) (.node 7807504320 (.leaf 7798550760) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 33 4 17625722400) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 8380532160 (.node 8147739600 (.node 8031343320 (.leaf 7981459200) (.leaf 8129832480)) (.node 8322334020 (.leaf 8264135880) .empty)) (.node 8748099360 (.node 8690922240 (.leaf 8613324720) (.leaf 8713092960)) (.node 8846117280 (.leaf 8812861200) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 33 4 17625722400) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 7914947040 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 33 4 17625722400) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 6750984240 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 33 4 17625722400) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 4456314720 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 33 4 17625722400) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 9660891240 (.node 9389299920 (.node 9108008910 (.leaf 9001312320) (.leaf 9311702400)) (.node 9644263200 (.leaf 9421251840) .empty)) (.node 9893683800 (.node 9777287520 (.leaf 9669844800) (.leaf 9843799680)) (.node 10010080080 (.leaf 9992172960) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 33 4 17625722400) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 10675201680 (.node 10475665200 (.node 10242872640 (.leaf 10215485280) (.leaf 10314501120)) (.node 10610439840 (.leaf 10575433440) .empty)) (.node 11251640400 (.node 10863652800 (.leaf 10708457760) (.leaf 11174042880)) (.node 11283592320 (.leaf 11261340090) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 33 4 17625722400) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 10184674500 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 33 4 17625722400) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 11872420560 (.node 11706140160 (.node 11532185280 (.leaf 11523231720) (.leaf 11639628000)) (.node 11854513440 (.leaf 11756024280) .empty)) (.node 12176841600 (.node 12077825760 (.leaf 12047014980) (.leaf 12105213120)) (.node 12437773920 (.leaf 12338005680) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 33 4 17625722400) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 13169407680 (.node 13036383360 (.node 12725993280 (.leaf 12570798240) (.leaf 12791338560)) (.node 13123680570 (.leaf 13113980880) .empty)) (.node 13568480640 (.node 13385572200 (.leaf 13368944160) (.leaf 13501968480)) (.node 13657163520 (.leaf 13618364760) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 33 4 17625722400) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 12537542160 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 33 4 17625722400) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 11506603680 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 33 4 17625722400) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 14200346160 (.node 13940166240 (.node 13812358560 (.leaf 13734761040) (.leaf 13909355460)) (.node 14039182080 (.leaf 13967553600) .empty)) (.node 14588333760 (.node 14399882640 (.leaf 14300114400) (.leaf 14433138720)) (.node 14734399680 (.leaf 14653679040) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 33 4 17625722400) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 15480705240 (.node 15247912680 (.node 15031748160 (.leaf 14986021050) (.leaf 15231284640)) (.node 15430821120 (.leaf 15364308960) .empty)) (.node 15771695940 (.node 15579194400 (.leaf 15519504000) (.leaf 15674699040)) (.node 15829894080 (.leaf 15802506720) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 33 4 17625722400) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 14898723840 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 33 4 17625722400) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 16596740160 (.node 16223850720 (.node 16062686640 (.leaf 15946290360) (.leaf 16162454880)) (.node 16450674240 (.leaf 16295479200) .empty)) (.node 16894088640 (.node 16834577760 (.leaf 16761064320) (.leaf 16848361530)) (.node 17110253160 (.leaf 17093625120) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 33 4 17625722400) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 17925027120 (.node 17634036420 (.node 17441534880 (.leaf 17381844480) (.leaf 17537039520)) (.node 17763863040 (.leaf 17692234560) .empty)) (.node 18216017820 (.node 18086191200 (.leaf 18024795360) (.leaf 18157819680)) (.node 18459080640 (.leaf 18313014720) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 33 4 17625722400) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 17226649440 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 33 4 17625722400) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 15901522560 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 33 4 17625722400) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 13716853920 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 33 4 17625722400) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 8912629440 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 33 4 17625722400) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 19253314080 (.node 18756429120 (.node 18710702010 (.leaf 18696918240) (.leaf 18739801080)) (.node 18972593640 (.leaf 18955965600) (.leaf 19088989920))) (.node 19626203520 (.node 19496376900 (.leaf 19399380000) (.leaf 19554575040)) (.node 19787367600 (.leaf 19687599360) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 33 4 17625722400) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 40505905440 (.node 40040320320 (.node 39874039920 (.leaf 39861249120) (.leaf 39973808160)) (.node 40195515360 (.leaf 40069419390) .empty)) (.node 40855094280 (.node 40705441920 (.leaf 40564103580) (.leaf 40738698000)) (.node 40971490560 (.leaf 40904978400) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 33 4 17625722400) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 39807527760 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 33 4 17625722400) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 41401261440 (.node 41146084980 (.node 41094012960 (.leaf 41078933280) (.leaf 41126685600)) (.node 41281880640 (.leaf 41204283120) .empty)) (.node 41723589600 (.node 41636612160 (.leaf 41437075680) (.leaf 41669868240)) (.node 41836148640 (.leaf 41736380400) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 33 4 17625722400) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 42717434760 (.node 42368245920 (.node 41931759870 (.leaf 41902660800) (.leaf 42057855840)) (.node 42601038480 (.leaf 42567782400) .empty)) (.node 42956353440 (.node 42833831040 (.leaf 42767318880) (.leaf 42915993120)) (.node 43008425460 (.leaf 42989026080) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 33 4 17625722400) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 41847886080 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 33 4 17625722400) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 41053652640 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 33 4 17625722400) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 43598720880 (.node 43498952640 (.node 43263601920 (.leaf 43144221120) (.leaf 43299416160)) (.node 43585930080 (.leaf 43532208720) .empty)) (.node 43920196320 (.node 43765001280 (.leaf 43710226560) (.leaf 43794100350)) (.node 44346982680 (.leaf 44230586400) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 33 4 17625722400) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 45006561600 (.node 44696171520 (.node 44579775240 (.leaf 44463378960) (.leaf 44629659360)) (.node 44928964080 (.leaf 44870765940) .empty)) (.node 45361293120 (.node 45137252160 (.leaf 45125942400) (.leaf 45161756640)) (.node 45448270560 (.leaf 45394549200) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 33 4 17625722400) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 44430122880 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 33 4 17625722400) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 46209323160 (.node 45770598720 (.node 45627341760 (.leaf 45572567040) (.leaf 45656440830)) (.node 46092926880 (.leaf 45782536800) .empty)) (.node 46491999840 (.node 46366800480 (.leaf 46292463360) (.leaf 46442115720)) (.node 46674908280 (.leaf 46558512000) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 33 4 17625722400) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 47223633600 (.node 46999592640 (.node 46868902080 (.leaf 46791304560) (.leaf 46988282880)) (.node 47123865360 (.leaf 47024097120) .empty)) (.node 47434907520 (.node 47310611040 (.leaf 47256889680) (.leaf 47323401840)) (.node 47518781310 (.leaf 47489682240) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 33 4 17625722400) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 46733106420 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 33 4 17625722400) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 45461061360 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 33 4 17625722400) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 43066623600 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 33 4 17625722400) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 48304456200 (.node 48071663640 (.node 47800072320 (.leaf 47644877280) (.leaf 47955267360)) (.node 48229140960 (.leaf 48154803840) .empty)) (.node 48653645040 (.node 48420852480 (.leaf 48354340320) (.leaf 48595446900)) (.node 48886437600 (.leaf 48731242560) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 33 4 17625722400) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 49507217760 (.node 49180491360 (.node 49119230160 (.leaf 49085974080) (.leaf 49172951520)) (.node 49495279680 (.leaf 49352022720) .empty)) (.node 49934004120 (.node 49672112490 (.leaf 49662412800) (.leaf 49817607840)) (.node 50091481440 (.leaf 50017144320) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 33 4 17625722400) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 48986205840 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 33 4 17625722400) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 50885714880 (.node 50593583040 (.node 50457787380 (.leaf 50283192960) (.leaf 50515985520)) (.node 50848546320 (.leaf 50748778080) .empty)) (.node 51042831840 (.node 50981570640 (.leaf 50948314560) (.leaf 51035292000)) (.node 51357620160 (.leaf 51214363200) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 33 4 17625722400) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 52029137160 (.node 51796344600 (.node 51534452970 (.leaf 51524753280) (.leaf 51679948320)) (.node 51953821920 (.leaf 51879484800) .empty)) (.node 52378326000 (.node 52145533440 (.leaf 52067935920) (.leaf 52320127860)) (.node 52611118560 (.leaf 52455923520) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 33 4 17625722400) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 51369558240 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 33 4 17625722400) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 50166796680 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 33 4 17625722400) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 53223730560 (.node 52897632480 (.node 52810655040 (.leaf 52748055360) (.leaf 52843911120)) (.node 53219960640 (.leaf 53076703680) .empty)) (.node 53741825280 (.node 53542288800 (.leaf 53396793450) (.leaf 53658685080)) (.node 53930276400 (.leaf 53891477640) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 33 4 17625722400) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 54610395840 (.node 54357062760 (.node 54240666480 (.leaf 54182468340) (.leaf 54318264000)) (.node 54573227280 (.leaf 54473459040) .empty)) (.node 55086071040 (.node 54939044160 (.leaf 54706251600) (.leaf 55082301120)) (.node 55404629280 (.leaf 55259133930) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 33 4 17625722400) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 54007873920 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 33 4 17625722400) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 56335799520 (.node 56044808820 (.node 55792616880 (.leaf 55604165760) (.leaf 55870214400)) (.node 56180604480 (.leaf 56103006960) .empty)) (.node 56568592080 (.node 56472736320 (.leaf 56435567760) (.leaf 56490994560)) (.node 56801384640 (.leaf 56626790220) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 33 4 17625722400) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 57589297920 (.node 57266969760 (.node 57121474410 (.leaf 57067433280) (.leaf 57150573480)) (.node 57466506240 (.leaf 57383366040) .empty)) (.node 58042944960 (.node 57907149300 (.leaf 57732554880) (.leaf 57965347440)) (.node 58198140000 (.leaf 58098371760) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 33 4 17625722400) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 56944641600 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 33 4 17625722400) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 55521025560 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 33 4 17625722400) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 52710886800 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 33 4 17625722400) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 47632939200 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 33 4 17625722400) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 18623404800 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 33 4 17625722400) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (33 * maximumGapScale : ℕ) 21
      (4 * (maximumGapScale / 10) : ℕ) 14300114400 =
      [0, 1396755360, 1596291840, 4722363360, 6717728160, 7914947040, 25540669440, 25540669440, 26338815360, 32923519200, 34320274560, 36914248800, 37313321760, 40838466240, 44496635040, 55471141440, 56468823840, 58863261600, 61590260160, 70569401760, 71168011200] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 33 4 14300114400 = 17625722400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 33 4 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 33 4 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 33 4 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 33 4 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 33 4 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 33 4 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 33 4 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 33 4 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 33 4 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 33 4 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 33 4 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 33 4 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 33 4 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 33 4 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 33 4 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 33 4 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 33 4 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 33 4 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 33 4 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 33 4 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 33 4 20 phases = true := by
  decide +kernel

theorem exactSample_33_4 :
    ramseyMaxGap ((33 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ)/10) =
      ((17625722400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 33 4 (by decide) 17625722400 14300114400 phases ?_ phasesBound witnessGap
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
