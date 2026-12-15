#if COUNT==4
#include "params4.h"
#elif COUNT==5
#include "params5.h"
#elif COUNT==6 || COUNT==7
#include "params6.h"
#elif COUNT>=8
#include "params8.h"
#else
#include "params0.h"
#endif
