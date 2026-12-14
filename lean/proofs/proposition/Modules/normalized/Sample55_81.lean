import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1230474960 (.node 581981400 (.node 232792560 (.node 174594420 (.leaf 99768240) .empty) (.leaf 543182640)) (.node 1008767760 (.leaf 764889840) (.leaf 1092334320))) (.node 1629547920 (.node 1343034000 (.leaf 1280359080) (.leaf 1605043440)) (.node 1895596560 (.leaf 1681279600) (.leaf 2017535520))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 55 81 29431630800) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3190627440 (.node 2754711960 (.node 2386123740 (.leaf 2353791440) (.leaf 2560718160)) (.node 3026303280 (.leaf 2775603600) (.leaf 3135852720))) (.node 3579185610 (.node 3300176880 (.leaf 3245402160) (.leaf 3491888400)) (.node 3802278480 (.leaf 3591656640) (.leaf 4157010000))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 55 81 29431630800) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2095133040 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 55 81 29431630800) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5287716720 (.node 4772247480 (.node 4684950270 (.node 4458872880 (.leaf 4423058640) .empty) (.leaf 4722363360)) (.node 4888643760 (.leaf 4836912080) (.leaf 5199033840))) (.node 5623778160 (.node 5509423920 (.leaf 5354228880) (.leaf 5587021440)) (.node 5853070080 (.leaf 5819814000) (.leaf 5878012140))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 55 81 29431630800) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 14096882800 (.node 6418423440 (.node 6246600360 (.leaf 6142142160) (.leaf 6285399120)) (.node 6647520880 (.leaf 6595789200) (.leaf 6983776800))) (.node 14665931280 (.node 14307788880 (.leaf 14200346160) (.leaf 14333370480)) (.node 14986021050 (.leaf 14898723840) (.leaf 14998492080))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 55 81 29431630800) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 5975009040 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 55 81 29431630800) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4190266080 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 55 81 29431630800) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 16295479200 (.node 15991058160 (.node 15441906480 (.node 15234979760 (.leaf 15131516400) .empty) (.leaf 15907491600)) (.node 16179082920 (.leaf 16129198800) (.leaf 16243747520))) (.node 16993856880 (.node 16580003440 (.leaf 16528271760) (.leaf 16916259360)) (.node 17259905520 (.leaf 17252515280) (.leaf 17284847580))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 55 81 29431630800) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 18308450160 (.node 17692234560 (.node 17653435800 (.leaf 17459442000) (.leaf 17674327440)) (.node 18198900720 (.leaf 17925027120) (.leaf 18253675440))) (.node 19055733840 (.node 18390612240 (.leaf 18363224880) (.leaf 18701002320)) (.node 19088989920 (.leaf 19063124080) (.leaf 19101242160))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 55 81 29431630800) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 17304246960 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 55 81 29431630800) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 20252952720 (.node 19787367600 (.node 19521318960 (.node 19496376900 (.leaf 19357596720) .empty) (.leaf 19583674110)) (.node 20186440560 (.leaf 19864965120) (.leaf 20201221040))) (.node 20689438770 (.node 20485745280 (.leaf 20408147760) (.leaf 20602141560)) (.node 20790166320 (.leaf 20776735980) (.leaf 20873732880))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 55 81 29431630800) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 22218756560 (.node 21546244720 (.node 21209988800 (.leaf 21184122960) (.leaf 21317147280)) (.node 21821239440 (.leaf 21649708080) (.leaf 21882500640))) (.node 22580878320 (.node 22447854000 (.leaf 22270488240) (.leaf 22473435600)) (.node 22724135280 (.leaf 22619677080) (.leaf 22891268400))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 55 81 29431630800) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 21040866000 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 55 81 29431630800) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 19127788680 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 55 81 29431630800) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 15082507440 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 55 81 29431630800) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 24143914080 (.node 23512048560 (.node 23279256000 (.node 23046463440 (.leaf 23013207360) .empty) (.leaf 23356853520)) (.node 23667243600 (.leaf 23578560720) (.leaf 24094029960))) (.node 24831206400 (.node 24443218800 (.leaf 24156704880) (.leaf 24709267440)) (.node 25199794620 (.leaf 25167462320) (.leaf 25274620800))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 55 81 29431630800) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 26305559280 (.node 25839974160 (.node 25730424720 (.leaf 25374389040) (.leaf 25785199440)) (.node 26176230080 (.leaf 25894748880) (.leaf 26189163000))) (.node 26512486000 (.node 26405327520 (.leaf 26392856490) (.leaf 26480153700)) (.node 26970680880 (.leaf 26848741920) (.leaf 27184997840))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 55 81 29431630800) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 25287091830 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 55 81 29431630800) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 28666740960 (.node 28101387600 (.node 27585918360 (.node 27536034240 (.leaf 27523243440) .empty) (.leaf 27857509680)) (.node 28559971440 (.leaf 28323094800) (.leaf 28633484880))) (.node 29099070000 (.node 28788679920 (.leaf 28691683020) (.leaf 29060271240)) (.node 29232094320 (.leaf 29206512720) (.leaf 29409460080))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 55 81 29431630800) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 30806215440 (.node 30362801040 (.node 30030240240 (.leaf 29797447680) (.leaf 30133703600)) (.node 30495825360 (.leaf 30469959520) (.leaf 30639082320))) (.node 31077806760 (.node 30990509550 (.leaf 30889782000) (.leaf 31027922640)) (.node 31426995600 (.leaf 31194203040) (.leaf 31478727280))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 55 81 29431630800) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 29461191760 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 55 81 29431630800) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 27236729520 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 55 81 29431630800) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 32578706160 (.node 32202970800 (.node 32158629360 (.node 31892580720 (.leaf 31814983200) .empty) (.leaf 32183571420)) (.node 32552159640 (.leaf 32322351600) (.leaf 32573051280))) (.node 32978946000 (.node 32624214480 (.leaf 32590958400) (.leaf 32823750960)) (.node 33289336080 (.leaf 33261948720) (.leaf 33316723440))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 55 81 29431630800) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 34395100740 (.node 34005620880 (.node 33754921200 (.leaf 33426272880) (.leaf 33987713760)) (.node 34220506320 (.leaf 34026512520) (.leaf 34375701360))) (.node 34763688960 (.node 34427433040 (.leaf 34420042800) (.leaf 34686091440)) (.node 35151676560 (.leaf 35099944880) (.leaf 35298703440))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 55 81 29431630800) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 33371498160 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 55 81 29431630800) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 36215871120 (.node 35588162610 (.node 35500865400 (.leaf 35436200800) (.leaf 35550749520)) (.node 35772456720 (.leaf 35688890160) (.leaf 36082846800))) (.node 36681456240 (.node 36444968560 (.leaf 36238041840) (.leaf 36548431920)) (.node 36781224480 (.leaf 36693927270) (.leaf 37014017040))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 55 81 29431630800) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 38255577360 (.node 37583065520 (.node 37479602160 (.leaf 37372159440) (.leaf 37518400920)) (.node 37886989140 (.leaf 37812162960) (.leaf 37945187280))) (.node 39055428720 (.node 38721162480 (.leaf 38477284560) (.leaf 38992753800)) (.node 39341942640 (.leaf 39317438160) (.leaf 39393674320))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 55 81 29431630800) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 37346577840 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 55 81 29431630800) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 35384469120 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 55 81 29431630800) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 31493507760 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 55 81 29431630800) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 22988265300 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 55 81 29431630800) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 40738698000 (.node 40273112880 (.node 40098518460 (.node 40066186160 (.leaf 39729930240) .empty) (.leaf 40173344640)) (.node 40467106680 (.leaf 40402442080) (.leaf 40487998320))) (.node 40957796880 (.node 40848247440 (.leaf 40793472720) (.leaf 40903022160)) (.node 41291580330 (.leaf 41204283120) (.leaf 41304051360))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 55 81 29431630800) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 42397344990 (.node 41902660800 (.node 41747465760 (.leaf 41514673200) (.leaf 41869404720)) (.node 42135453360 (.leaf 42037435440) (.leaf 42171267600))) (.node 42549306800 (.node 42434758080 (.leaf 42421967280) (.leaf 42484642200)) (.node 42911428560 (.leaf 42601038480) (.leaf 43000111440))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 55 81 29431630800) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 41411209840 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 55 81 29431630800) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 43997793840 (.node 43590406860 (.node 43532208720 (.node 43299416160 (.leaf 43221818640) .empty) (.leaf 43565464800)) (.node 43854536880 (.leaf 43687403760) (.leaf 43958995080))) (.node 44696171520 (.node 44308183920 (.leaf 44130818160) (.leaf 44359915600)) (.node 45261524880 (.leaf 45032427440) (.leaf 45394549200))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 55 81 29431630800) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 46170524400 (.node 45826878240 (.node 45704939280 (.leaf 45537806160) (.leaf 45801936180)) (.node 46056170160 (.leaf 45860134320) (.leaf 46092926880))) (.node 46791304560 (.node 46392231600 (.leaf 46325719440) (.leaf 46480914480)) (.node 46957584960 (.leaf 46907700840) (.leaf 46994998050))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 55 81 29431630800) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 45433347960 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 55 81 29431630800) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 43066623600 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 55 81 29431630800) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 48434546160 (.node 47877669840 (.node 47515548080 (.node 47489682240 (.leaf 47256889680) .empty) (.leaf 47522938320)) (.node 48324996720 (.leaf 48188059920) (.leaf 48379771440))) (.node 48886437600 (.node 48653645040 (.leaf 48489320880) (.leaf 48776167440)) (.node 48925236360 (.leaf 48904344720) (.leaf 49119230160))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 55 81 29431630800) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 50050400400 (.node 49584815280 (.node 49318766640 (.leaf 49293824580) (.leaf 49326156880)) (.node 49784351760 (.leaf 49662412800) (.leaf 49998668720))) (.node 50587614000 (.node 50399589240 (.leaf 50336914320) (.leaf 50449473360)) (.node 50915058480 (.leaf 50671180560) (.leaf 51136765680))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 55 81 29431630800) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 49274425200 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 55 81 29431630800) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 52270883280 (.node 51796344600 (.node 51592651110 (.node 51580180080 (.leaf 51505353900) .empty) (.leaf 51679948320)) (.node 51912740880 (.leaf 51809277520) (.leaf 52020183600))) (.node 52710886800 (.node 52611118560 (.leaf 52378326000) (.leaf 52698415770)) (.node 52794902160 (.leaf 52785712980) (.leaf 52843911120))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 55 81 29431630800) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 54628654080 (.node 53891477640 (.node 53703452880 (.leaf 53619886320) (.leaf 53841593520)) (.node 54292398160 (.leaf 54240666480) (.leaf 54506715120))) (.node 54997242300 (.node 54964910000 (.leaf 54706251600) (.leaf 54972300240)) (.node 55171836720 (.leaf 55016641680) (.leaf 55365830520))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 55 81 29431630800) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 53154301200 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 55 81 29431630800) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 51447155760 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 55 81 29431630800) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 47221075440 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 55 81 29431630800) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 56413397040 (.node 55911295440 (.node 55637421840 (.node 55514899440 (.leaf 55404629280) .empty) (.leaf 55856520720)) (.node 56020844880 (.leaf 55966070160) (.leaf 56103006960))) (.node 57034177200 (.node 56775518800 (.leaf 56768128560) (.leaf 56801384640)) (.node 57208771620 (.leaf 57069991440) (.leaf 57296068830))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 55 81 29431630800) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 58198140000 (.node 57898835280 (.node 57577359840 (.leaf 57499762320) (.leaf 57810152400)) (.node 57965347440 (.leaf 57913615760) (.leaf 58120542480))) (.node 58489130700 (.node 58430932560 (.leaf 58401833490) (.leaf 58464188640)) (.node 58753260720 (.leaf 58586127600) (.leaf 58857718920))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 55 81 29431630800) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 57383366040 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 55 81 29431630800) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 60160248720 (.node 59533634160 (.node 59258639440 (.node 59029542000 (.leaf 58922383520) .empty) (.leaf 59362102800)) (.node 59931151280 (.leaf 59594895360) (.leaf 59982882960))) (.node 60436530000 (.node 60293273040 (.leaf 60185830320) (.leaf 60332071800)) (.node 60700660020 (.leaf 60603663120) (.leaf 60725602080))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 55 81 29431630800) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 61806424680 (.node 61290955440 (.node 61069248240 (.leaf 60991650720) (.leaf 61224443280)) (.node 61690028400 (.leaf 61379638320) (.leaf 61741760080))) (.node 62155613520 (.node 61869099600 (.leaf 61856308800) (.leaf 62119799280)) (.node 62421662160 (.leaf 62253631440) (.leaf 62543601120))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 55 81 29431630800) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 60758858160 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 55 81 29431630800) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 58896517680 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 55 81 29431630800) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 64017954000 (.node 63442819440 (.node 63086783760 (.node 62999486550 (.leaf 62987015520) .empty) (.leaf 63388044720)) (.node 63552368880 (.leaf 63497594160) (.leaf 63888624800))) (.node 64561136640 (.node 64192548420 (.leaf 64117722240) (.leaf 64224880720)) (.node 64683075600 (.leaf 64599935400) (.leaf 64897392560))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 55 81 29431630800) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 66345879600 (.node 65569904400 (.node 65248428960 (.leaf 65235638160) (.leaf 65298313080)) (.node 66035489520 (.leaf 65813782320) (.leaf 66272366160))) (.node 66918907440 (.node 66772665960 (.leaf 66404077740) (.leaf 66811464720)) (.node 67121854800 (.leaf 66944489040) (.leaf 67509842400))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 55 81 29431630800) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 64949124240 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 55 81 29431630800) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 68702904270 (.node 68075195760 (.node 67742634960 (.leaf 67609610640) (.leaf 67846098320)) (.node 68518610160 (.leaf 68208220080) (.leaf 68602176720))) (.node 68906597760 (.node 68790201480 (.leaf 68740317360) (.leaf 68854866080)) (.node 69139390320 (.leaf 68992363440) (.leaf 69191122000))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 55 81 29431630800) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 70070560560 (.node 69871024080 (.node 69604975440 (.leaf 69527377920) (.leaf 69863633840)) (.node 69915365520 (.leaf 69895966140) (.leaf 70034746320))) (.node 70536145680 (.node 70285446000 (.leaf 70264554360) (.leaf 70303353120)) (.node 70974343440 (.leaf 70919568720) (.leaf 71001730800))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 55 81 29431630800) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 69205902480 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 55 81 29431630800) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 67597139610 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 55 81 29431630800) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 62879857040 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 55 81 29431630800) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 55386722160 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 55 81 29431630800) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 39607991280 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 55 81 29431630800) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (55 * maximumGapScale : ℕ) 21
      (81 * (maximumGapScale / 10) : ℕ) 42434758080 =
      [0, 11273811120, 40705441920, 40705441920, 59195822400, 59362102800, 63319576320, 66744952560, 68407756560, 68806829520, 84636723600, 87097673520, 90855610560, 95777510400, 102728031120, 102927567600, 104424091200, 114234634800, 118192108320, 122714935200, 127437298560] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 55 81 42434758080 = 29431630800 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 55 81 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 55 81 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 55 81 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 55 81 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 55 81 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 55 81 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 55 81 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 55 81 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 55 81 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 55 81 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 55 81 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 55 81 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 55 81 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 55 81 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 55 81 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 55 81 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 55 81 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 55 81 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 55 81 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 55 81 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 55 81 20 phases = true := by
  decide +kernel

theorem exactSample_55_81 :
    ramseyMaxGap ((55 : ℕ) : ℝ) 21 (((81 : ℕ) : ℝ)/10) =
      ((29431630800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 55 81 (by decide) 29431630800 42434758080 phases ?_ phasesBound witnessGap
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
