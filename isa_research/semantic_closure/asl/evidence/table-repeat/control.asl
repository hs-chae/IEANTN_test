integer RepeatCount(integer target)
    integer count = 0;
    repeat
        count = count + 1;
    until count == target;
    return count;

integer TableLevelWitness()
    integer level = 2;
    integer reads = 0;
    boolean blocktranslate;
    repeat
        reads = reads + 1;
        if level == 3 then
            blocktranslate = TRUE;
        else
            level = level + 1;
            blocktranslate = FALSE;
    until blocktranslate;
    return 10 * reads + level;
